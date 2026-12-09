module

public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.ContactIncidence.Ordinate
public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Filling
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Contacts
public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.Manifold
import Purelib.Data.Fin
import Purelib.Data.Fin.Sum
import Purelib.Data.List.Flatten
import Purelib.Data.List.OfFn.Basic
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Field
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Rational.Affine
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Topology.Chain.PathBoundary
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Cut.JumpPaths
import Purelib.Topology.Surface.Sewing.SewnPrimitiveFaces
import Purelib.Topology.Surface.Sewing.SewingRetraction
import Purelib.Topology.Surface.Triangulation.Corner

/-!
# Contract an original boundary inside its linear curve face

The same three signed sides read actual finite or reciprocal fan queries
at every local clock. Scaling their native outer clock keeps each piece
inside its original face, preserves the three joins, and contracts to its
first vertex. The indexed side word supplies the same original face filling.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FaceCone

open Purelib.Data
open Purelib.Data.Fin (addCasesDependent cases_induction)
open Purelib.Data.Rat
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Projective.Line (GaussianLine Proj)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Chain.PathBoundary (PathEndpoints)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Cut.JumpPaths
open Purelib.Topology.Surface.Sewing
open Purelib.Topology.Surface.Sewing.SewingRetraction (WordRoute)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- Multiply two actual unit clocks and retain the original closed unit bounds. -/
@[expose] def radialClock (scale radial : UnitParameter) : UnitParameter :=
  ⟨scale.val * radial.val,
    Fraction.Order.Arithmetic.mul_nonneg_direct scale.property.1 radial.property.1,
    ((Fraction.Order.Arithmetic.mul_le_mul_of_nonneg_left_direct radial.property.2 scale.property.1).trans_eq
      (Fraction.Field.mul_one_direct scale.val)).trans scale.property.2⟩

/-- At full scale the original outer chart clock is unchanged. -/
theorem radialClock_one (radial : UnitParameter) :
    radialClock ⟨1, by decide, by decide⟩ radial = radial :=
  Subtype.ext ((Fraction.mul_comm 1 radial.val).trans (Fraction.Field.mul_one_direct radial.val))

/-- Zero scale reads the original first-vertex clock. -/
theorem radialClock_zero (radial : UnitParameter) :
    radialClock ⟨0, by decide, by decide⟩ radial = ⟨0, by decide, by decide⟩ :=
  Subtype.ext (Fraction.Field.zero_mul_direct radial.val)

/-- Keep the original side clock's inner parameter and scale its own outer parameter. -/
@[expose] def clocks (side : Fin 3) (scale time : UnitParameter) : UnitParameter × UnitParameter :=
  let localClocks := sideClocks side time
  (radialClock scale localClocks.1, localClocks.2)

/-- A face's original radial-zero reading ignores its inner clock, including at the reciprocal apex. -/
theorem radialZero_ordinate (saved : LinearCharts curve degree) (face : Fin 6) (first last : UnitParameter) :
    saved.faceOrdinate face (⟨0, by decide, by decide⟩, first) =
      saved.faceOrdinate face (⟨0, by decide, by decide⟩, last) := by
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  refine addCasesDependent (leftSize := 2) (rightSize := 4)
    (motive := fun index =>
      saved.faceOrdinate index (zero, first) = saved.faceOrdinate index (zero, last)) ?_ ?_ face
  · intro half
    have collapse (time : UnitParameter) :
        saved.finitePoint half zero time = corner saved.radius (Box.Square.face half).first :=
      Affine.line_zero _ _
    exact (saved.faceOrdinate_finite half (zero, first)).trans
      ((congrArg Proj.affine ((collapse first).trans (collapse last).symm)).trans
        (saved.faceOrdinate_finite half (zero, last)).symm)
  · intro side
    have firstRead := saved.faceOrdinate_fan side (zero, first)
    have lastRead := saved.faceOrdinate_fan side (zero, last)
    have collapse := (saved.fan_apex side first).trans (saved.fan_apex side last).symm
    exact firstRead.trans
      ((congrArg (fun point => (⟨1, point⟩ : GaussianLine)) collapse).trans lastRead.symm)

/-- The coned side's physical ordinate uses the original face and actual varied clocks. -/
def ordinate (saved : LinearCharts curve degree) (face : Fin 6) (side : Fin 3) (scale time : UnitParameter) :
    GaussianLine :=
  saved.faceOrdinate face (clocks side scale time)

/-- Prepare an original face query at the same signed side's coned clocks. -/
def prepare (saved : LinearCharts curve degree) (face : Fin 6) (side : Fin 3) (scale time : UnitParameter) :
    saved.FaceQuery face (clocks side scale time).1 (clocks side scale time).2 :=
  saved.prepareFace face (clocks side scale time).1 (clocks side scale time).2

/-- The actual prepared output reads the original physical point of this deformation. -/
theorem prepare_ordinate (saved : LinearCharts curve degree) (face : Fin 6) (side : Fin 3)
    (scale time : UnitParameter) :
    (prepare saved face side scale time).ordinate = ordinate saved face side scale time :=
  (prepare saved face side scale time).ordinate_eq

/-- The full-scale query reads the original oriented side at every unchanged side clock. -/
theorem ordinate_one (saved : LinearCharts curve degree) (face : Fin 6) (side : Fin 3) (time : UnitParameter) :
    ordinate saved face side ⟨1, by decide, by decide⟩ time =
      saved.faceOrdinate face (sideClocks side time) := by
  let localClocks := sideClocks side time
  exact congrArg (fun radial => saved.faceOrdinate face (radial, localClocks.2))
    (radialClock_one localClocks.1)

/-- The zero-scale query is the original first vertex of its own face. -/
theorem ordinate_zero (saved : LinearCharts curve degree) (face : Fin 6) (side : Fin 3) (time : UnitParameter) :
    ordinate saved face side ⟨0, by decide, by decide⟩ time =
      saved.faceOrdinate face (⟨0, by decide, by decide⟩, ⟨0, by decide, by decide⟩) := by
  let localClocks := sideClocks side time
  exact (congrArg (fun radial => saved.faceOrdinate face (radial, localClocks.2))
    (radialClock_zero localClocks.1)).trans
      (radialZero_ordinate saved face localClocks.2 ⟨0, by decide, by decide⟩)

/-- The same three original side pieces join at every intermediate scale.

The first two joins have the same two clocks. The closing join has two
inner clocks at radial zero and hence reads the same actual first vertex.
-/
theorem ordinate_join (saved : LinearCharts curve degree) (face : Fin 6) (side : Fin 3)
    (scale : UnitParameter) :
    ordinate saved face side scale ⟨1, by decide, by decide⟩ =
      ordinate saved face (Corner.nextPosition side) scale ⟨0, by decide, by decide⟩ := by
  let zero : UnitParameter := ⟨0, by decide, by decide⟩
  let one : UnitParameter := ⟨1, by decide, by decide⟩
  refine cases_induction ?_ (fun remaining => ?_) side
  · rfl
  · refine cases_induction ?_ (fun remaining => ?_) remaining
    · have reversed : reverseTime zero = one := Subtype.ext (by decide : 1 - (0 : Rational) = 1)
      have same : sideClocks 1 one = sideClocks 2 zero :=
        congrArg (fun radial : UnitParameter => (radial, one)) reversed.symm
      exact congrArg (fun value : UnitParameter × UnitParameter =>
        saved.faceOrdinate face (radialClock scale value.1, value.2)) same
    · refine cases_induction ?_ (fun empty => ?_) remaining
      · have reversed : reverseTime one = zero := Subtype.ext (by decide : 1 - (1 : Rational) = 0)
        have start : sideClocks 2 one = (zero, one) :=
          congrArg (fun radial : UnitParameter => (radial, one)) reversed
        have finish : sideClocks 0 zero = (zero, zero) := (rfl)
        let read := fun value : UnitParameter × UnitParameter =>
          saved.faceOrdinate face (radialClock scale value.1, value.2)
        have collapse : radialClock scale zero = zero :=
          Subtype.ext (Fraction.Field.mul_zero_direct scale.val)
        exact (congrArg read start).trans
          ((congrArg (fun radial => saved.faceOrdinate face (radial, one)) collapse).trans
            ((radialZero_ordinate saved face one zero).trans
              ((congrArg (fun radial => saved.faceOrdinate face (radial, zero)) collapse).symm.trans
                (congrArg read finish).symm)))
      · exact (Nat.not_lt_zero _ empty.isLt).elim

/-- Adjacent actual prepared queries read the same point throughout the contraction. -/
theorem prepare_join (saved : LinearCharts curve degree) (face : Fin 6) (side : Fin 3)
    (scale : UnitParameter) :
    (prepare saved face side scale ⟨1, by decide, by decide⟩).ordinate =
      (prepare saved face (Corner.nextPosition side) scale ⟨0, by decide, by decide⟩).ordinate :=
  (prepare_ordinate saved face side scale ⟨1, by decide, by decide⟩).trans
    ((ordinate_join saved face side scale).trans
      (prepare_ordinate saved face (Corner.nextPosition side) scale ⟨0, by decide, by decide⟩).symm)

/-- The original mate reads the same full-scale side at its reversed local clock.

The left and right native queries remain independently prepared on their
own original face positions. Their comparison uses the actual saved
atlas's signed side router.
-/
theorem prepare_one_mate (saved : LinearCharts curve degree) (occurrence : Fin 6 × Fin 3)
    (time : UnitParameter) :
    let route := Sphere.sidePair occurrence
    let mate := Sphere.pairOccurrence route.1 (!route.2)
    (prepare saved occurrence.1 occurrence.2 ⟨1, by decide, by decide⟩ time).ordinate.Equivalent
      (prepare saved mate.1 mate.2 ⟨1, by decide, by decide⟩ (reverseTime time)).ordinate := by
  let route := Sphere.sidePair occurrence
  let mate := Sphere.pairOccurrence route.1 (!route.2)
  let one : UnitParameter := ⟨1, by decide, by decide⟩
  have first := (prepare_ordinate saved occurrence.1 occurrence.2 one time).trans
    (ordinate_one saved occurrence.1 occurrence.2 time)
  have second := (prepare_ordinate saved mate.1 mate.2 one (reverseTime time)).trans
    (ordinate_one saved mate.1 mate.2 (reverseTime time))
  exact Eq.mpr (congrArg₂ Proj.Equivalent first second)
    (SphereContact.sideOrdinate_equivalent saved occurrence time)

/-- The three actual directed corner occurrences of the same atlas face, in their original order. -/
@[expose] def boundaryWord (saved : LinearCharts curve degree) (face : Fin 6) : List (OrientedEdge 5) :=
  List.ofFn (fun side : Fin 3 => (saved.chartCorner (face, side)).edge)

/-- Those actual occurrences read exactly the original oriented face boundary. -/
theorem boundaryWord_eq (saved : LinearCharts curve degree) (face : Fin 6) :
    boundaryWord saved face = (saved.face face).boundary := by
  let index := Fin.cast Sphere.triangles_length.symm face
  have faceRead : saved.indexed.triangulation.faces index = saved.face face :=
    saved.indexed.triangulation_faces index
  have sideRead (side : Fin 3) :
      (saved.chartCorner (face, side)).edge =
        ⟨SewnPrimitiveFaces.corner (saved.face face) side,
          SewnPrimitiveFaces.corner (saved.face face) (Corner.nextPosition side)⟩ :=
    congrArg (fun triangle : OrientedTriangle 5 =>
      (⟨SewnPrimitiveFaces.corner triangle side,
        SewnPrimitiveFaces.corner triangle (Corner.nextPosition side)⟩ : OrientedEdge 5)) faceRead
  exact (List.OfFn.Basic.ofFn_congr sideRead).trans (by rfl)

/-- The exact same original face at each of the coned path's sides supplies the word support. -/
theorem boundaryWord_supported (saved : LinearCharts curve degree) (face : Fin 6) :
    CutPath.Supported Sphere.sourceEdges (boundaryWord saved face) := by
  have original : saved.face face ∈ List.ofFn saved.indexed.faces :=
    List.OfFn.Basic.mem_ofFn.mpr ⟨Fin.cast Sphere.triangles_length.symm face, rfl⟩
  have member : saved.face face ∈ Sphere.triangles := saved.indexed.faces_eq ▸ original
  rewrite [boundaryWord_eq]
  intro edge onBoundary
  exact Or.inl (List.Flatten.mem_flatMap.mpr ⟨saved.face face, member, onBoundary⟩)

/-- The actual signed boundary word begins and ends at the first vertex of that face. -/
theorem boundaryWord_closed (saved : LinearCharts curve degree) (face : Fin 6) :
    PathEndpoints OrientedEdge.start OrientedEdge.finish (boundaryWord saved face)
      (saved.face face).first (saved.face face).first := by
  rewrite [boundaryWord_eq]
  exact .cons (.cons (.cons (.nil _)))

/-- Apply the original signed atlas filling to the exact full-scale path word. -/
def fillBoundary (saved : LinearCharts curve degree) (face : Fin 6) :
    WordRoute saved.face [] (boundaryWord saved face) :=
  saved.fill (boundaryWord saved face) (boundaryWord_supported saved face) (boundaryWord_closed saved face)

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts.FaceCone
