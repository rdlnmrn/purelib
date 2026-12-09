module

public import Purelib.Geometry.Rational.Box.Square.Cap
public import Purelib.Geometry.Rational.Affine.Triangle
import Purelib.Geometry.Rational.Affine.Segment
import Purelib.Geometry.Rational.Box.Segment
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
public import Purelib.Topology.Surface.Boundary.BoundaryCaps
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.VertexSewing
import Purelib.Data.Fin
public import Purelib.Data.Fin.Cyclic.Successor
public import Purelib.Data.Fin.Cyclic.Predecessor
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Cast
import Purelib.Data.List.OfFn.Basic
public import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Topology.Surface.Boundary.BoundaryPotential
import Purelib.Topology.Chain.PathBoundary.Vertices
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Surface.Cut.JumpPaths
import Purelib.Data.Vector.Basic
import Purelib.Data.List.Membership
import Purelib.Tactic.Ring

/-!
# The square cap closed by its opposite fan

Two original square faces and four opposite fan faces share five vertices.
The saved incidence bank retains those exact occurrences in source order.
-/

public section

namespace Purelib.Geometry.Rational.Box.Square.Sphere

open Purelib.Data
open Purelib.Data.Fin (addCases addCases_left addCases_right cases_induction)
open Purelib.Data.Fin.Cyclic
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Sewing

/-- Include each original square corner in the five-vertex bank. -/
@[expose] def vertex (corner : Fin 4) : Fin 5 := Fin.castAdd 1 corner

/-- The additional vertex at the common apex of the opposite fan. -/
@[expose] def apex : Fin 5 := 4

/-- The original positively ordered square boundary in the same vertex bank. -/
@[expose] def boundary : List (Stokes.OrientedEdge 5) :=
  Square.quadrilateral.boundary.map (VertexSewing.OrientedEdge.map vertex)

/-- The four opposite fan faces over the same saved cyclic square boundary. -/
@[expose] def caps : List (Stokes.OrientedTriangle 5) := BoundaryCaps.fan apex boundary

/-- The two original square faces followed by the four original opposite fan occurrences. -/
@[expose] def triangles : List (Stokes.OrientedTriangle 5) :=
  (List.ofFn Square.face).map (VertexSewing.OrientedTriangle.map vertex) ++ caps

/-- The six retained triangles preserve every original source and fan orientation. -/
theorem triangles_eq : triangles =
    [⟨0, 1, 2⟩, ⟨0, 2, 3⟩, ⟨4, 1, 0⟩, ⟨4, 2, 1⟩, ⟨4, 3, 2⟩, ⟨4, 0, 3⟩] := rfl

/-- The saved opposite fan has one face for each original square side. -/
theorem caps_length : caps.length = 4 := rfl

/-- The same complete bank contains precisely six face occurrences. -/
theorem triangles_length : triangles.length = 6 := rfl

/-- Retain the actual ordered face vector and its original automatic edge incidence.

The original indexed constructor cancels opposite directed occurrences once.
Later face and boundary readers consume this same saved bank.
-/
@[expose] def indexed : BoundaryCaps.Indexed triangles := BoundaryCaps.Indexed.build triangles

/-- The saved face vector materializes the same original source and cap triangles. -/
theorem faces_eq : List.ofFn indexed.faces = triangles := indexed.faces_eq

/-- Embed an original square-half index in the complete retained face bank. -/
@[expose] def finiteIndex (half : Fin 2) : Fin 6 := Fin.castAdd 4 half

/-- Embed an original cyclic fan-side occurrence in the complete retained face bank. -/
@[expose] def infinityIndex (side : Fin 4) : Fin 6 := Fin.natAdd 2 side

/-- Decode a saved face occurrence as its original square half or opposite fan side. -/
@[expose] def decode (index : Fin 6) : Sum (Fin 2) (Fin 4) :=
  addCases Sum.inl Sum.inr index

/-- Decoding a source-face embedding returns its same original bounded half. -/
theorem decode_finiteIndex (half : Fin 2) : decode (finiteIndex half) = Sum.inl half :=
  addCases_left Sum.inl Sum.inr half

/-- Decoding a fan-face embedding returns its same original cyclic side. -/
theorem decode_infinityIndex (side : Fin 4) : decode (infinityIndex side) = Sum.inr side :=
  addCases_right Sum.inl Sum.inr side

/-- Read one original face from the saved indexed vector. -/
def face (index : Fin 6) : Stokes.OrientedTriangle 5 :=
  indexed.faces (Fin.cast triangles_length.symm index)

/-- The face reader retains its original indexed-vector expression. -/
private theorem face_eq_impl (index : Fin 6) :
    face index = indexed.faces (Fin.cast triangles_length.symm index) := rfl

/-- Read the same saved indexed face at its original transported bounded position. -/
theorem face_eq (index : Fin 6) :
    face index = indexed.faces (Fin.cast triangles_length.symm index) := face_eq_impl index

/-- Both source occurrences retain their original triangles. -/
private theorem finite_face_impl (half : Fin 2) :
    face (finiteIndex half) = VertexSewing.OrientedTriangle.map vertex (Square.face half) := by
  refine cases_induction (by rfl) (fun index => ?_) half
  refine cases_induction (by rfl) (fun empty => ?_) index
  exact (Nat.not_lt_zero _ empty.isLt).elim

/-- A source-face query returns the same original square triangle under the corner inclusion. -/
theorem finite_face (half : Fin 2) :
    face (finiteIndex half) = VertexSewing.OrientedTriangle.map vertex (Square.face half) :=
  finite_face_impl half

/-- All four opposite fan occurrences retain their original cyclic vertices. -/
private theorem infinity_face_impl (side : Fin 4) :
    face (infinityIndex side) =
      ⟨apex, vertex (Square.edge side).finish, vertex (Square.edge side).start⟩ := by
  refine cases_induction (by rfl) (fun third => ?_) side
  refine cases_induction (by rfl) (fun second => ?_) third
  refine cases_induction (by rfl) (fun first => ?_) second
  refine cases_induction (by rfl) (fun empty => ?_) first
  exact (Nat.not_lt_zero _ empty.isLt).elim

/-- A fan-face query retains the original apex and the oppositely directed same square side. -/
theorem infinity_face (side : Fin 4) :
    face (infinityIndex side) =
      ⟨apex, vertex (Square.edge side).finish, vertex (Square.edge side).start⟩ :=
  infinity_face_impl side

/-- Every directed occurrence is paired internally, leaving no residual boundary. -/
theorem closed : indexed.triangulation.boundary = [] := by decide

/-- The actual retained cancellation has nine internal opposite-edge pairs. -/
theorem internalEdges_length : indexed.triangulation.internalEdges.length = 9 := by decide

/-- The original diagonal, radial-side and outer-side contact indices of this same face bank. -/
abbrev SidePair := Sum Unit (Sum (Fin 4) (Fin 4))

/-- The original square half containing one directed exterior side. -/
@[expose] def outerHalf (side : Fin 4) : Fin 2 := if side.val < 2 then 0 else 1

/-- The bounded boundary-side position of an exterior edge in its original square half. -/
@[expose] def outerSide (side : Fin 4) : Fin 3 :=
  if side.val = 0 then 0 else if side.val = 3 then 2 else 1

/-- Read both exact signed face-side occurrences of one original contact.

False selects the first occurrence and true selects its opposite. The
radial case uses the original cyclic successor, including its wraparound;
the exterior case keeps the same square-side label in the opposite fan.
-/
@[expose] def pairOccurrence (pair : SidePair) (reversed : Bool) : Fin 6 × Fin 3 :=
  match pair with
  | .inl _ => if reversed then (finiteIndex 1, 0) else (finiteIndex 0, 2)
  | .inr (.inl side) =>
    if reversed then (infinityIndex (Successor.cyclicSuccessor (by decide) side), 2)
    else (infinityIndex side, 0)
  | .inr (.inr side) =>
    if reversed then (infinityIndex side, 1) else (finiteIndex (outerHalf side), outerSide side)

/-- Locate an actual signed boundary occurrence in its original contact pair.

All six original faces and all three cyclic sides are inspected directly.
The result retains which occurrence was supplied, including the closing
radial occurrence and both opposite directions of the finite diagonal.
-/
@[expose] def sidePair (occurrence : Fin 6 × Fin 3) : SidePair × Bool :=
  match decode occurrence.1 with
  | .inl half =>
    if half.val = 0 then
      if occurrence.2.val = 0 then (.inr (.inr 0), false)
      else if occurrence.2.val = 1 then (.inr (.inr 1), false) else (.inl (), false)
    else
      if occurrence.2.val = 0 then (.inl (), true)
      else if occurrence.2.val = 1 then (.inr (.inr 2), false) else (.inr (.inr 3), false)
  | .inr side =>
    if occurrence.2.val = 0 then (.inr (.inl side), false)
    else if occurrence.2.val = 1 then (.inr (.inr side), true)
    else (.inr (.inl (Predecessor.cyclicPredecessor (by decide) side)), true)

/-- The contact decoder recovers every original face-side occurrence exactly.

The finite identity checks all eighteen ordered occurrences of the saved
bank, rather than deriving coverage from its internal-edge count.
-/
theorem pairOccurrence_sidePair (index : Fin 6) (side : Fin 3) :
    pairOccurrence (sidePair (index, side)).1 (sidePair (index, side)).2 = (index, side) :=
  (by decide : ∀ index : Fin 6, ∀ side : Fin 3,
    pairOccurrence (sidePair (index, side)).1 (sidePair (index, side)).2 = (index, side)) index side

/-- Both signed entries of every contact retain their exact original pair and direction. -/
theorem sidePair_pairOccurrence (pair : SidePair) (reversed : Bool) :
    sidePair (pairOccurrence pair reversed) = (pair, reversed) := by
  cases pair with
  | inl value => cases value; cases reversed <;> rfl
  | inr kind =>
    cases kind with
    | inl side =>
      exact (by decide : ∀ side : Fin 4, ∀ reversed : Bool,
        sidePair (pairOccurrence (.inr (.inl side)) reversed) = (.inr (.inl side), reversed)) side reversed
    | inr side =>
      exact (by decide : ∀ side : Fin 4, ∀ reversed : Bool,
        sidePair (pairOccurrence (.inr (.inr side)) reversed) = (.inr (.inr side), reversed)) side reversed

/-- The two actual saved edges of each contact have precisely opposite orientations. -/
theorem pair_opposite (pair : SidePair) :
    (face (pairOccurrence pair true).1).edge (pairOccurrence pair true).2 =
      ((face (pairOccurrence pair false).1).edge (pairOccurrence pair false).2).reverse := by
  cases pair with
  | inl value => cases value; rfl
  | inr kind =>
    cases kind with
    | inl side =>
      exact (by decide : ∀ side : Fin 4,
        (face (pairOccurrence (.inr (.inl side)) true).1).edge
            (pairOccurrence (.inr (.inl side)) true).2 =
          ((face (pairOccurrence (.inr (.inl side)) false).1).edge
            (pairOccurrence (.inr (.inl side)) false).2).reverse) side
    | inr side =>
      exact (by decide : ∀ side : Fin 4,
        (face (pairOccurrence (.inr (.inr side)) true).1).edge
            (pairOccurrence (.inr (.inr side)) true).2 =
          ((face (pairOccurrence (.inr (.inr side)) false).1).edge
            (pairOccurrence (.inr (.inr side)) false).2).reverse) side

/-- The original cancellation retains these same nine directed face-side representatives.

The order is the automatic cancellation order of the saved indexed bank.
In particular the final radial pair uses its original closing occurrence;
no independent pairing or replacement triangulation is constructed.
-/
theorem internalEdges_eq : indexed.triangulation.internalEdges =
    [(face 0).edge 0, (face 0).edge 1, (face 0).edge 2, (face 1).edge 1, (face 1).edge 2,
      (face 2).edge 0, (face 2).edge 2, (face 3).edge 0, (face 4).edge 0] := by decide

open Purelib.Data.List
open Purelib.Data.Gaussian
open Basic (Canonical)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Surface.Cut.JumpPaths

section RadialFaceParameters

open Purelib.Data.Rat

/-- The same finite radial point from the true zero center to an original square-side reading. -/
@[expose] def radialPoint (radius : Fraction.Rational) (side : Fin 4)
    (radial time : Fraction.Rational) : Canonical :=
  Affine.line 0 (Square.edgePoint radius side time - 0) radial

/-- Interpolating two original side readings gives that same complete radial source, with its exact mixed clock. -/
theorem radial_between (radius : Fraction.Rational) (side : Fin 4)
    (radial first last time : Fraction.Rational) :
    Affine.Triangle.point 0 (Square.edgePoint radius side first) (Square.edgePoint radius side last) radial time =
      radialPoint radius side radial (first + time * (last - first)) :=
  congrArg (fun point : Canonical => Affine.line 0 (point - 0) radial)
    (Affine.line_between (Square.corner radius (Square.edge side).start)
      (Square.corner radius (Square.edge side).finish) first last time)

/-- The zero center and every original unit radial side reading remain in the same actual square. -/
theorem radialPoint_inside {radius : Fraction.Rational} (nonnegative : 0 ≤ radius) (side : Fin 4)
    {radial time : Fraction.Rational} (radialUnit : 0 ≤ radial ∧ radial ≤ 1) (timeUnit : 0 ≤ time ∧ time ≤ 1) :
    (Box.symmetric radius nonnegative).Contains (radialPoint radius side radial time) := by
  have lower : -radius ≤ (0 : Fraction.Rational) :=
    (Fraction.Order.Arithmetic.neg_le_neg_direct nonnegative).trans_eq (by ring1)
  have center : (Box.symmetric radius nonnegative).Contains 0 := ⟨lower, nonnegative, lower, nonnegative⟩
  exact Box.contains_line center (Square.edgePoint_inside nonnegative side timeUnit) radialUnit

/-- The original square determinant is the same positive affine-triangle area. -/
private theorem face_determinant (radius : Fraction.Rational) (half : Fin 2) :
    Affine.Triangle.determinant (Square.corner radius (Square.face half).first)
      (Square.corner radius (Square.face half).second) (Square.corner radius (Square.face half).third) =
        Square.faceArea radius half := by
  unfold Affine.Triangle.determinant Square.faceArea
  ring1

/-- The true zero center belongs to both original finite square faces. -/
private theorem center_in_face (radius : Fraction.Rational) (half : Fin 2) :
    Affine.Triangle.Contains (Square.corner radius (Square.face half).first)
      (Square.corner radius (Square.face half).second) (Square.corner radius (Square.face half).third) 0 := by
  have halfCoefficient : (1 / 2 : Fraction.Rational) * 2 = 1 :=
    Fraction.Field.div_mul_cancel_of_ne 1 2 (by decide)
  refine cases_induction ?_ (fun half => ?_) half
  · refine ⟨1 / 2, 1, by decide, by decide, ?_⟩
    change Affine.Triangle.point (⟨-radius, -radius⟩ : Canonical) ⟨radius, -radius⟩ ⟨radius, radius⟩
      (1 / 2) 1 = 0
    apply Basic.ext <;>
      simp only [-eq_self, -iff_self, Affine.Triangle.point, Affine.line,
        Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
        Basic.mul_re, Basic.mul_im, Basic.zero_re, Basic.zero_im, Cast.ofCoordinate_re,
        Cast.ofCoordinate_im] <;>
        calc
          _ = ((1 / 2 : Fraction.Rational) * 2) * radius - radius := by ring1
          _ = 0 := by rewrite [halfCoefficient]; ring1
  · refine cases_induction ?_ (fun empty => ?_) half
    · refine ⟨1 / 2, 0, by decide, by decide, ?_⟩
      change Affine.Triangle.point (⟨-radius, -radius⟩ : Canonical) ⟨radius, radius⟩ ⟨-radius, radius⟩
        (1 / 2) 0 = 0
      apply Basic.ext <;>
        simp only [-eq_self, -iff_self, Affine.Triangle.point, Affine.line,
          Basic.add_re, Basic.add_im, Basic.sub_re, Basic.sub_im,
          Basic.mul_re, Basic.mul_im, Basic.zero_re, Basic.zero_im, Cast.ofCoordinate_re,
          Cast.ofCoordinate_im] <;>
          calc
            _ = ((1 / 2 : Fraction.Rational) * 2) * radius - radius := by ring1
            _ = 0 := by rewrite [halfCoefficient]; ring1
    · exact (Nat.not_lt_zero _ empty.isLt).elim

/-- An original side belongs to its SAME retained finite half, including its closing reversed side. -/
private theorem side_in_face (radius : Fraction.Rational) (side : Fin 4)
    {time : Fraction.Rational} (unit : 0 ≤ time ∧ time ≤ 1) :
    Affine.Triangle.Contains (Square.corner radius (Square.face (outerHalf side)).first)
      (Square.corner radius (Square.face (outerHalf side)).second)
      (Square.corner radius (Square.face (outerHalf side)).third) (Square.edgePoint radius side time) := by
  refine cases_induction (by exact Affine.Triangle.contains_firstSide _ _ _ unit) (fun side => ?_) side
  refine cases_induction (by exact Affine.Triangle.contains_middleSide _ _ _ unit) (fun side => ?_) side
  refine cases_induction (by exact Affine.Triangle.contains_middleSide _ _ _ unit) (fun side => ?_) side
  refine cases_induction ?_ (fun empty => ?_) side
  · have reverseUnit : 0 ≤ 1 - time ∧ 1 - time ≤ 1 :=
      ⟨Fraction.Order.Arithmetic.sub_nonneg_direct unit.2,
        (Fraction.Order.Arithmetic.sub_le_sub_left_direct unit.1 1).trans_eq (by ring1)⟩
    have member := Affine.Triangle.contains_lastSide (Square.corner radius 0) (Square.corner radius 2)
      (Square.corner radius 3) reverseUnit
    exact Eq.mp (congrArg (Affine.Triangle.Contains (Square.corner radius 0) (Square.corner radius 2)
      (Square.corner radius 3)) (Affine.Segment.line_reverse (Square.corner radius 3)
        (Square.corner radius 0) time)) member
  · exact (Nat.not_lt_zero _ empty.isLt).elim

/-- Compute original finite-face parameters from an actual supplied point value. -/
@[expose] def radialParameters (radius : Fraction.Rational) (side : Fin 4) (point : Canonical) :
    Fraction.Rational × Fraction.Rational :=
  let actual := Square.face (outerHalf side)
  let first := Square.corner radius actual.first
  let second := Square.corner radius actual.second
  let third := Square.corner radius actual.third
  let area := Affine.Triangle.determinant first second third
  let firstReading := Affine.Triangle.determinant first second point
  let lastReading := Affine.Triangle.determinant third first point
  Affine.Triangle.parameters area firstReading lastReading

/-- The computed parameters read the actual radial point in its original finite face, including center and corners. -/
theorem radialParameters_spec {radius : Fraction.Rational} (positive : 0 < radius) (side : Fin 4)
    {radial time : Fraction.Rational} (radialUnit : 0 ≤ radial ∧ radial ≤ 1) (timeUnit : 0 ≤ time ∧ time ≤ 1)
    (point : Canonical) (read : point = radialPoint radius side radial time) :
    let times := radialParameters radius side point
    (0 ≤ times.1 ∧ times.1 ≤ 1) ∧ (0 ≤ times.2 ∧ times.2 ≤ 1) ∧
      Affine.Triangle.point (Square.corner radius (Square.face (outerHalf side)).first)
        (Square.corner radius (Square.face (outerHalf side)).second)
        (Square.corner radius (Square.face (outerHalf side)).third) times.1 times.2 = point := by
  let first := Square.corner radius (Square.face (outerHalf side)).first
  let second := Square.corner radius (Square.face (outerHalf side)).second
  let third := Square.corner radius (Square.face (outerHalf side)).third
  let finish := Square.edgePoint radius side time
  have orientation : 0 < Affine.Triangle.determinant first second third :=
    Eq.mpr (congrArg (fun area : Fraction.Rational => 0 < area) (face_determinant radius (outerHalf side)))
      (Square.faceArea_positive positive (outerHalf side))
  have center := Affine.Triangle.determinants_nonnegative first second third 0 orientation.le
    (center_in_face radius _)
  have boundary := Affine.Triangle.determinants_nonnegative first second third finish orientation.le
    (side_in_face radius side timeUnit)
  have firstBound := Affine.Triangle.determinant_line_nonnegative first second 0 finish radialUnit
    center.1 boundary.1
  have middleBound := Affine.Triangle.determinant_line_nonnegative second third 0 finish radialUnit
    center.2.1 boundary.2.1
  have lastBound := Affine.Triangle.determinant_line_nonnegative third first 0 finish radialUnit
    center.2.2 boundary.2.2
  have firstActual : 0 ≤ Affine.Triangle.determinant first second point :=
    Eq.mpr (congrArg (fun value : Canonical => 0 ≤ Affine.Triangle.determinant first second value) read) firstBound
  have middleActual : 0 ≤ Affine.Triangle.determinant second third point :=
    Eq.mpr (congrArg (fun value : Canonical => 0 ≤ Affine.Triangle.determinant second third value) read) middleBound
  have lastActual : 0 ≤ Affine.Triangle.determinant third first point :=
    Eq.mpr (congrArg (fun value : Canonical => 0 ≤ Affine.Triangle.determinant third first value) read) lastBound
  exact Affine.Triangle.parameters_spec first second third point orientation firstActual middleActual lastActual

/-- Retain those same computed finite-face parameters with their exact unit and actual-point readbacks. -/
def prepareRadialParameters {radius : Fraction.Rational} (positive : 0 < radius) (side : Fin 4)
    {radial time : Fraction.Rational} (radialUnit : 0 ≤ radial ∧ radial ≤ 1) (timeUnit : 0 ≤ time ∧ time ≤ 1)
    (point : Canonical) (read : point = radialPoint radius side radial time) :
    {times : Fraction.Rational × Fraction.Rational //
      (0 ≤ times.1 ∧ times.1 ≤ 1) ∧ (0 ≤ times.2 ∧ times.2 ≤ 1) ∧
        Affine.Triangle.point (Square.corner radius (Square.face (outerHalf side)).first)
          (Square.corner radius (Square.face (outerHalf side)).second)
          (Square.corner radius (Square.face (outerHalf side)).third) times.1 times.2 = point} :=
  let times := radialParameters radius side point
  ⟨times, radialParameters_spec positive side radialUnit timeUnit point read⟩

end RadialFaceParameters

/-- The original directed edge occurrences of all six retained triangles.

Every occurrence is retained in source-face order and in the original cyclic
order within its face. Supported words may use either orientation.
-/
@[expose] def sourceEdges : List (Stokes.OrientedEdge 5) :=
  triangles.flatMap Stokes.OrientedTriangle.boundary

/-- The four actual radial edges from the common fan apex to the original corners. -/
@[expose] def star : List (Stokes.OrientedEdge 5) :=
  List.ofFn fun corner : Fin 4 => ⟨apex, vertex corner⟩

/-- Read the same original square side in the retained five-vertex bank. -/
private def baseEdge (side : Fin 4) : Stokes.OrientedEdge 5 :=
  VertexSewing.OrientedEdge.map vertex (Square.edge side)

/-- The same diagonal of the first original square face. -/
private def diagonal : Stokes.OrientedEdge 5 := ⟨0, 2⟩

/-- Casting the negative integer unit gives the original Gaussian negative unit. -/
private theorem cast_negative_one : ((-1 : Int) : Canonical) = -1 := by decide

/-- Both radial edges replacing a square side belong to the same apex star. -/
private theorem side_radials (side : Fin 4) :
    (⟨apex, (baseEdge side).start⟩ : Stokes.OrientedEdge 5) ∈ star ∧
      (⟨apex, (baseEdge side).finish⟩ : Stokes.OrientedEdge 5) ∈ star :=
  (by decide : ∀ side : Fin 4,
    (⟨apex, (baseEdge side).start⟩ : Stokes.OrientedEdge 5) ∈ star ∧
      (⟨apex, (baseEdge side).finish⟩ : Stokes.OrientedEdge 5) ∈ star) side

/-- Replace one original side by its two radial edges and its negative opposite fan face.

The path starts and finishes at that same directed side's endpoints. The
single correction retains its actual original fan index and sign.
-/
private def sideRoute (side : Fin 4) :
    SewingRetraction.EdgeRoute face star (baseEdge side) :=
  { path := [⟨(baseEdge side).start, apex⟩, ⟨apex, (baseEdge side).finish⟩]
    endpoints := .cons (.cons (.nil _))
    supported := fun edge member => by
      rcases Membership.mem_cons.mp member with same | remaining
      · cases same
        exact Or.inr (side_radials side).1
      · rcases Membership.mem_cons.mp remaining with same | absent
        · cases same
          exact Or.inl (side_radials side).2
        · exact (List.not_mem_nil absent).elim
    correction := [(-1, infinityIndex side)]
    value_eq := fun value anti => by
      change value (baseEdge side) =
        (value ⟨(baseEdge side).start, apex⟩ +
          (value ⟨apex, (baseEdge side).finish⟩ + 0)) +
          (((-1 : Int) : Canonical) *
            SewingRetraction.wordValue value (face (infinityIndex side)).boundary + 0)
      rewrite [infinity_face side]
      change value (baseEdge side) =
        (value ⟨(baseEdge side).start, apex⟩ +
          (value ⟨apex, (baseEdge side).finish⟩ + 0)) +
          (((-1 : Int) : Canonical) *
            (value ⟨apex, (baseEdge side).finish⟩ +
              (value (baseEdge side).reverse +
                (value ⟨(baseEdge side).start, apex⟩ + 0))) + 0)
      rewrite [cast_negative_one, anti (baseEdge side)]
      ring1 }

/-- Replace the original square diagonal by its radial path and three signed original faces.

The first original finite face and first two opposite fan faces occur with
multiplicity minus one. The shared radial edge cancels by antisymmetry.
-/
private def diagonalRoute : SewingRetraction.EdgeRoute face star diagonal :=
  { path := [⟨0, apex⟩, ⟨apex, 2⟩]
    endpoints := .cons (.cons (.nil _))
    supported := fun edge member => by
      rcases Membership.mem_cons.mp member with same | remaining
      · cases same
        exact Or.inr (by decide : (⟨apex, 0⟩ : Stokes.OrientedEdge 5) ∈ star)
      · rcases Membership.mem_cons.mp remaining with same | absent
        · cases same
          exact Or.inl (by decide : (⟨apex, 2⟩ : Stokes.OrientedEdge 5) ∈ star)
        · exact (List.not_mem_nil absent).elim
    correction := [(-1, finiteIndex 0), (-1, infinityIndex 0), (-1, infinityIndex 1)]
    value_eq := fun value anti => by
      have first := (sideRoute 0).value_eq value anti
      have second := (sideRoute 1).value_eq value anti
      change value ⟨0, 1⟩ =
        (value ⟨0, apex⟩ + (value ⟨apex, 1⟩ + 0)) +
          (((-1 : Int) : Canonical) *
            SewingRetraction.wordValue value (face (infinityIndex 0)).boundary + 0) at first
      change value ⟨1, 2⟩ =
        (value ⟨1, apex⟩ + (value ⟨apex, 2⟩ + 0)) +
          (((-1 : Int) : Canonical) *
            SewingRetraction.wordValue value (face (infinityIndex 1)).boundary + 0) at second
      have finiteValue : SewingRetraction.wordValue value (face (finiteIndex 0)).boundary =
          value ⟨0, 1⟩ + (value ⟨1, 2⟩ + (value diagonal.reverse + 0)) := by
        rewrite [finite_face (0 : Fin 2)]
        rfl
      change value diagonal =
        (value ⟨0, apex⟩ + (value ⟨apex, 2⟩ + 0)) +
          (((-1 : Int) : Canonical) *
            SewingRetraction.wordValue value (face (finiteIndex 0)).boundary +
            (((-1 : Int) : Canonical) *
              SewingRetraction.wordValue value (face (infinityIndex 0)).boundary +
              (((-1 : Int) : Canonical) *
                SewingRetraction.wordValue value (face (infinityIndex 1)).boundary + 0)))
      rewrite [cast_negative_one] at first second ⊢
      calc
        value diagonal = value ⟨0, 1⟩ + value ⟨1, 2⟩ -
            SewingRetraction.wordValue value (face (finiteIndex 0)).boundary := by
          rewrite [finiteValue, anti diagonal]
          ring1
        _ = ((value ⟨0, apex⟩ + (value ⟨apex, 1⟩ + 0)) +
              (-1 * SewingRetraction.wordValue value (face (infinityIndex 0)).boundary + 0)) +
            ((value ⟨1, apex⟩ + (value ⟨apex, 2⟩ + 0)) +
              (-1 * SewingRetraction.wordValue value (face (infinityIndex 1)).boundary + 0)) -
            SewingRetraction.wordValue value (face (finiteIndex 0)).boundary :=
          congrArg (fun total : Canonical => total -
            SewingRetraction.wordValue value (face (finiteIndex 0)).boundary)
            (congrArg₂ (· + ·) first second)
        _ = _ := by
          have middle := anti (⟨apex, 1⟩ : Stokes.OrientedEdge 5)
          change value ⟨1, apex⟩ = -value ⟨apex, 1⟩ at middle
          rewrite [middle]
          ring1 }

/-- Every supported original edge is radial, a same square side, or its same diagonal.

The finite check retains both endpoint coordinates and both possible
orientations. It ranges only over the actual five-vertex incidence bank.
-/
private theorem edge_cases (edge : Stokes.OrientedEdge 5)
    (member : edge ∈ sourceEdges ∨ edge.reverse ∈ sourceEdges) :
    (edge ∈ star ∨ edge.reverse ∈ star) ∨
      edge = baseEdge 0 ∨ edge = (baseEdge 0).reverse ∨
      edge = baseEdge 1 ∨ edge = (baseEdge 1).reverse ∨
      edge = baseEdge 2 ∨ edge = (baseEdge 2).reverse ∨
      edge = baseEdge 3 ∨ edge = (baseEdge 3).reverse ∨
      edge = diagonal ∨ edge = diagonal.reverse := by
  have finite : ∀ start finish : Fin 5,
      let actual : Stokes.OrientedEdge 5 := ⟨start, finish⟩
      (actual ∈ sourceEdges ∨ actual.reverse ∈ sourceEdges) →
        (actual ∈ star ∨ actual.reverse ∈ star) ∨
          actual = baseEdge 0 ∨ actual = (baseEdge 0).reverse ∨
          actual = baseEdge 1 ∨ actual = (baseEdge 1).reverse ∨
          actual = baseEdge 2 ∨ actual = (baseEdge 2).reverse ∨
          actual = baseEdge 3 ∨ actual = (baseEdge 3).reverse ∨
          actual = diagonal ∨ actual = diagonal.reverse := by decide
  cases edge with
  | mk start finish => exact finite start finish member

/-- Route a supported original edge onto the same apex star with its complete signed face correction.

Radial edges retain their original one-edge route. The four same square
sides and the diagonal use their retained routes; the opposite directions
use the original route reversal and signed-correction negation.
-/
private def edgeRoute (edge : Stokes.OrientedEdge 5)
    (member : edge ∈ sourceEdges ∨ edge.reverse ∈ sourceEdges) :
    SewingRetraction.EdgeRoute face star edge := by
  by_cases radial : edge ∈ star ∨ edge.reverse ∈ star
  · exact SewingRetraction.EdgeRoute.identity edge radial
  by_cases first : edge = baseEdge 0
  · subst edge
    exact sideRoute 0
  by_cases firstReverse : edge = (baseEdge 0).reverse
  · subst edge
    exact (sideRoute 0).reverse
  by_cases second : edge = baseEdge 1
  · subst edge
    exact sideRoute 1
  by_cases secondReverse : edge = (baseEdge 1).reverse
  · subst edge
    exact (sideRoute 1).reverse
  by_cases third : edge = baseEdge 2
  · subst edge
    exact sideRoute 2
  by_cases thirdReverse : edge = (baseEdge 2).reverse
  · subst edge
    exact (sideRoute 2).reverse
  by_cases fourth : edge = baseEdge 3
  · subst edge
    exact sideRoute 3
  by_cases fourthReverse : edge = (baseEdge 3).reverse
  · subst edge
    exact (sideRoute 3).reverse
  by_cases across : edge = diagonal
  · subst edge
    exact diagonalRoute
  by_cases acrossReverse : edge = diagonal.reverse
  · subst edge
    exact diagonalRoute.reverse
  exact False.elim (by
    rcases edge_cases edge member with hit | hit | hit | hit | hit | hit | hit | hit | hit | hit | hit
    · exact radial hit
    · exact first hit
    · exact firstReverse hit
    · exact second hit
    · exact secondReverse hit
    · exact third hit
    · exact thirdReverse hit
    · exact fourth hit
    · exact fourthReverse hit
    · exact across hit
    · exact acrossReverse hit)

/-- Retain the complete original word route onto the same apex star.

The original generic constructor processes each supported occurrence once
in word order and concatenates all of its signed original face terms.
-/
def routeWord (word : List (Stokes.OrientedEdge 5))
    (supported : CutPath.Supported sourceEdges word) :
    SewingRetraction.WordRoute face star word :=
  SewingRetraction.routeWord edgeRoute word supported

/-- Every antisymmetric star reading has its exact original five-entry potential.

The apex has value zero and each original corner retains its own radial
edge reading. These values certify every original directed star edge.
-/
private def starPotential (value : Stokes.OrientedEdge 5 → Canonical) :
    BoundaryPotential star value :=
  { values := Vector.Basic.vectorOfFn fun index : Fin 5 =>
      if index = apex then 0 else value ⟨apex, index⟩
    increments := fun edge member => by
      obtain ⟨corner, same⟩ := OfFn.Basic.mem_ofFn.mp member
      cases same
      rewrite [Vector.Basic.vectorOfFn_apply, Vector.Basic.vectorOfFn_apply]
      have different : vertex corner ≠ apex :=
        (by decide : ∀ corner : Fin 4, vertex corner ≠ apex) corner
      change (if vertex corner = apex then 0 else value ⟨apex, vertex corner⟩) -
        (if apex = apex then 0 else value ⟨apex, apex⟩) = value ⟨apex, vertex corner⟩
      rewrite [ite_eq_right different, ite_eq_left rfl]
      exact Basic.sub_zero _ }

/-- Fill a supported closed original word by its complete ordered signed original face correction.

The same original star route is prepared once, retaining its signed face
terms. Its exact closed endpoints make its reading zero by the original
potential telescope. The returned original word route has literal empty
path and the unchanged full signed correction, with no face reading
assumed to vanish.
-/
def fill (word : List (Stokes.OrientedEdge 5))
    (supported : CutPath.Supported sourceEdges word) {anchor : Fin 5}
    (closed : PathEndpoints Stokes.OrientedEdge.start Stokes.OrientedEdge.finish word anchor anchor) :
    SewingRetraction.WordRoute face [] word :=
  let route := routeWord word supported
  { path := []
    supported := fun _ absent => (List.not_mem_nil absent).elim
    correction := route.correction
    endpoints := fun {start _finish} endpoints =>
      PathEndpoints.castFinish (closed.closed_endpoints endpoints) (.nil start)
    value_eq := fun value anti => by
      have endpointValue := (starPotential value).path_value anti (route.endpoints closed) route.supported
      have zero : SewingRetraction.wordValue value route.path = 0 :=
        endpointValue.trans (Basic.sub_self _)
      change SewingRetraction.wordValue value word =
        0 + SewingRetraction.faceValue face value route.correction
      exact (route.value_eq value anti).trans
        (congrArg (fun reading : Canonical => reading +
          SewingRetraction.faceValue face value route.correction) zero) }

end Purelib.Geometry.Rational.Box.Square.Sphere
