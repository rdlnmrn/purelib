module

public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere.ContactIncidence.Ordinate
import Purelib.Curves.Superelliptic.Charts.Linear.Sphere
import Purelib.Data.Fin
import Purelib.Data.Gaussian.Basic
import Purelib.Data.Gaussian.Field
import Purelib.Data.Rat.Fraction
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Geometry.Projective.Line.Gaussian
import Purelib.Geometry.Rational.Affine.ReciprocalRadial
import Purelib.Geometry.Rational.Box.Basic
import Purelib.Geometry.Rational.Box.Subdivision
import Purelib.Geometry.Rational.Box.Square.Cap
import Purelib.Geometry.Rational.Box.Square.Reciprocal
import Purelib.Geometry.Rational.Box.Square.Sphere
import Purelib.Polynomial.Dense.Gaussian.Basic
import Purelib.Topology.Polygon.Stokes
import Purelib.Topology.Surface.Sewing.VertexSewing

/-!
# Finite domain selection in the original linear curve atlas

The square and reciprocal fan selectors use the same original vertices,
face word and clocks as the retained indexed atlas. A homogeneous ordinate
is located in an actual original face without first preparing any
terminals or inverse outputs. The original two small reciprocal triangles
have a dedicated fan-only selection, including their zero apex.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts

open Purelib.Data
open Purelib.Data.Fin (addCases addCases_left cases_induction)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Projective.Line (GaussianLine Proj)
open Purelib.Geometry.Projective.Line.Gaussian.Proj (HasNonzeroCoordinate equivalent_trans affine_hasNonzeroCoordinate)
open Purelib.Geometry.Rational
open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Polygon.Stokes (OrientedEdge OrientedTriangle)
open Purelib.Topology.Surface.Sewing

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}
  {saved : LinearCharts curve degree}

/-- A projective point and its actual original indexed face and local clocks. -/
@[expose] def FaceLocation (saved : LinearCharts curve degree) (point : GaussianLine) : Type :=
  (index : Fin 6) × {clocks : UnitParameter × UnitParameter //
    (saved.faceOrdinate index clocks).Equivalent point}

namespace FaceLocation

variable {point : GaussianLine}

/-- The selected face of the same retained indexed atlas. -/
@[expose] def face (location : saved.FaceLocation point) : OrientedTriangle 5 :=
  saved.face location.1

/-- Prepare the actual local query once at the retained face and clocks. -/
def prepare (location : saved.FaceLocation point) :
    saved.FaceQuery location.1 location.2.val.1 location.2.val.2 :=
  saved.prepareFace location.1 location.2.val.1 location.2.val.2

/-- The actual query prepared at this location reads the supplied physical ordinate. -/
theorem prepare_ordinate (location : saved.FaceLocation point) :
    location.prepare.ordinate.Equivalent point :=
  Eq.mpr (congrArg (fun actual : GaussianLine => actual.Equivalent point)
    location.prepare.ordinate_eq) location.2.property

/-- Replace only the homogeneous representation of the same selected physical point. -/
private def transport (location : saved.FaceLocation point) {target : GaussianLine}
    (same : point.Equivalent target) (pointValid : HasNonzeroCoordinate point)
    (targetValid : HasNonzeroCoordinate target) : saved.FaceLocation target :=
  ⟨location.1, ⟨location.2.val, equivalent_trans location.2.property same pointValid targetValid⟩⟩

end FaceLocation

/-- The original square corner coordinates, read at the actual included sphere vertices. -/
private def coordinates (saved : LinearCharts curve degree) : Fin 5 → Canonical :=
  addCases (corner saved.radius) (fun _ : Fin 1 => 0)

/-- Every included vertex retains its original square corner value. -/
private theorem coordinates_vertex (saved : LinearCharts curve degree) (index : Fin 4) :
    coordinates saved (Sphere.vertex index) = corner saved.radius index :=
  addCases_left (corner saved.radius) (fun _ : Fin 1 => 0) index

/-- The retained sphere boundary is the original oriented square-cap boundary under the corner inclusion. -/
private theorem source_word :
    Sphere.boundary =
      cap.boundary.map (VertexSewing.OrientedEdge.map Sphere.vertex) :=
  (congrArg (fun word : List (OrientedEdge 4) =>
    word.map (VertexSewing.OrientedEdge.map Sphere.vertex)) cap_boundary).symm

/-- The selected original fan position reads the reversed inclusive square side. -/
private theorem cap_at (position : Fin Sphere.caps.length) :
    Sphere.caps[position.val]'position.isLt =
      ⟨Sphere.apex, Sphere.vertex (edge (Fin.cast Sphere.caps_length position)).finish,
        Sphere.vertex (edge (Fin.cast Sphere.caps_length position)).start⟩ := by
  refine cases_induction (by rfl) (fun third => ?_) position
  refine cases_induction (by rfl) (fun second => ?_) third
  refine cases_induction (by rfl) (fun first => ?_) second
  refine cases_induction (by rfl) (fun empty => ?_) first
  exact (Nat.not_lt_zero _ empty.isLt).elim

/-- Turn the stored square selector into the same indexed finite face at its actual clocks. -/
private def finiteLocation (saved : LinearCharts curve degree) {point : Canonical}
    (selected : InsideSelection saved.radius point) : saved.FaceLocation (Proj.affine point) := by
  let clocks := PointQuery.finiteClocks selected
  let index := Sphere.finiteIndex selected.1
  have read : saved.faceOrdinate index clocks = Proj.affine point :=
    (saved.faceOrdinate_finite selected.1 clocks).trans
      (congrArg Proj.affine selected.2.property.2.2.2.2)
  exact ⟨index, ⟨clocks, Eq.mpr
    (congrArg (fun value : GaussianLine => value.Equivalent (Proj.affine point)) read)
    (Proj.Equivalent.refl _)⟩⟩

/-- The original cyclic fan side and its two native clocks reconstruct the supplied true reciprocal coordinate. -/
@[expose] def FanLocation (saved : LinearCharts curve degree) (point : Canonical) : Type :=
  (side : Fin 4) × {clocks : UnitParameter × UnitParameter //
    saved.fanPoint side clocks.1 clocks.2 = point}

/-- Recover the actual fan occurrence and unchanged reversed clock from the original selection. -/
private def fanLocation (saved : LinearCharts curve degree) {point : Canonical}
    (selected : ReciprocalFanSelection saved.radius point Sphere.vertex Sphere.apex Sphere.caps
      (coordinates saved)) : saved.FanLocation point := by
  let position := selected.position
  let side := Fin.cast Sphere.caps_length position
  let parameters := selected.parameters
  have unit := selected.parameters_unit
  let clocks : UnitParameter × UnitParameter := (⟨parameters.1, unit.1⟩, ⟨parameters.2, unit.2⟩)
  let triangle := Sphere.caps[position.val]'position.isLt
  have triangleRead : triangle =
      ⟨Sphere.apex, Sphere.vertex (edge side).finish, Sphere.vertex (edge side).start⟩ :=
    cap_at position
  have second := (congrArg (fun face : OrientedTriangle 5 => coordinates saved face.second) triangleRead).trans
    (coordinates_vertex saved (edge side).finish)
  have third := (congrArg (fun face : OrientedTriangle 5 => coordinates saved face.third) triangleRead).trans
    (coordinates_vertex saved (edge side).start)
  have actual := congrArg₂ (fun first last : Canonical =>
    Affine.ReciprocalRadial.point first last ⟨parameters.1, parameters.2⟩) second third
  exact ⟨side, ⟨clocks, actual.symm.trans selected.point_read⟩⟩

namespace FanLocation

variable {point : Canonical}

/-- Prepare the actual reciprocal query at this location's unchanged local clocks. -/
def prepare (location : saved.FanLocation point) :
    saved.FanQuery location.1 location.2.val.1 location.2.val.2 :=
  saved.prepareFan location.1 location.2.val.1 location.2.val.2

/-- The retained original fan query reads the supplied true reciprocal coordinate. -/
theorem prepare_point (location : saved.FanLocation point) : location.prepare.point = point :=
  location.prepare.point_eq.trans location.2.property

/-- Include the original fan location at the same indexed face of the closed atlas. -/
def toFaceLocation (location : saved.FanLocation point) : saved.FaceLocation ⟨1, point⟩ := by
  let side := location.1
  let clocks := location.2.val
  let index := Sphere.infinityIndex side
  have read : saved.faceOrdinate index clocks = ⟨1, point⟩ :=
    (saved.faceOrdinate_fan side clocks).trans
      (congrArg (fun value : Canonical => (⟨1, value⟩ : GaussianLine)) location.2.property)
  exact ⟨index, ⟨clocks, Eq.mpr
    (congrArg (fun value : GaussianLine => value.Equivalent ⟨1, point⟩) read)
    (Proj.Equivalent.refl _)⟩⟩

end FanLocation

/-- The original finite and true reciprocal homogeneous pairs agree at a nonzero reciprocal coordinate. -/
private theorem inverse_affine (point : Canonical) (nonzero : point ≠ 0) :
    (Proj.affine point⁻¹ : GaussianLine).Equivalent ⟨1, point⟩ := by
  change point⁻¹ * point = (1 : Canonical) * 1
  exact (Canonical.inv_mul_cancel point nonzero).trans (Gaussian.Basic.one_mul 1).symm

/-- Locate a supplied true reciprocal coordinate in the original six-face atlas.

The original selector keeps strict square containment on its finite
branch. Its other branch keeps the same fan occurrence, including the
first actual apex face at reciprocal zero. Native clock reversal is
read from the original selection.
-/
def locateReciprocalFace (saved : LinearCharts curve degree) (point : Canonical) :
    saved.FaceLocation ⟨1, point⟩ :=
  let selected := locateReciprocal saved.radius saved.radius_positive point
    Sphere.vertex Sphere.apex Sphere.boundary source_word Sphere.caps rfl
    (coordinates saved) (coordinates_vertex saved)
  match selected with
  | .inl finite =>
    (finiteLocation saved finite.val).transport (inverse_affine point finite.property.1)
      (affine_hasNonzeroCoordinate _) (Or.inl (show (1 : Canonical) ≠ 0 by decide))
  | .inr fan => (fanLocation saved fan).toFaceLocation

/-- Select an original fan face from a geometric point in the admitted reciprocal square.

The original selector supplies the face and both native clocks, choosing
its genuine zero branch at the apex. Small-square containment eliminates
the finite branch and keeps the same selected fan payload.
-/
def locateSmallReciprocalPoint (saved : LinearCharts curve degree) (point : Canonical)
    (inside : (Box.symmetric (reciprocalDomainRadius saved.radius)
      (reciprocalDomainRadius_positive saved.radius_positive).le).Contains point) : saved.FanLocation point :=
  let selected := locateReciprocal saved.radius saved.radius_positive point
    Sphere.vertex Sphere.apex Sphere.boundary source_word Sphere.caps rfl
    (coordinates saved) (coordinates_vertex saved)
  fanLocation saved (selected.restrictSmall saved.radius_positive inside)

/-- Locate a point of either original small reciprocal triangle in an actual fan face.

Both supplied local clocks are unit clocks of the original cap on the
paid small reciprocal square. The original small-square selector derives
eligibility internally and retains the same physical reciprocal point,
including zero and every closed edge.
-/
def locateSmallReciprocalFace (saved : LinearCharts curve degree) (half : Fin 2)
    (outer inner : UnitParameter) :
    let radius := reciprocalDomainRadius saved.radius
    let triangle := Box.Square.face half
    saved.FanLocation (Affine.Triangle.point (corner radius triangle.first) (corner radius triangle.second)
      (corner radius triangle.third) outer.val inner.val) :=
  let radius := reciprocalDomainRadius saved.radius
  let triangle := Box.Square.face half
  let point := Affine.Triangle.point (corner radius triangle.first) (corner radius triangle.second)
    (corner radius triangle.third) outer.val inner.val
  let selected := locateSmallSquare saved.radius saved.radius_positive half
    ⟨(outer.val, inner.val), outer.property, inner.property⟩ ⟨point, rfl⟩
    Sphere.vertex Sphere.apex Sphere.boundary source_word Sphere.caps rfl
    (coordinates saved) (coordinates_vertex saved)
  fanLocation saved selected

/-- Normalize a nonzero numerator to the original true reciprocal coordinate. -/
private theorem reciprocal_representation (point : GaussianLine) (nonzero : point.p ≠ 0) :
    (⟨1, point.q / point.p⟩ : GaussianLine).Equivalent point := by
  change (1 : Canonical) * point.q = point.p * (point.q * point.p⁻¹)
  calc
    _ = point.q := Gaussian.Basic.one_mul _
    _ = point.q * 1 := (Gaussian.Basic.mul_one _).symm
    _ = point.q * (point.p * point.p⁻¹) :=
      congrArg (point.q * ·) (Canonical.mul_inv_cancel point.p nonzero).symm
    _ = (point.q * point.p) * point.p⁻¹ := (Gaussian.Basic.mul_assoc _ _ _).symm
    _ = (point.p * point.q) * point.p⁻¹ :=
      congrArg (· * point.p⁻¹) (Gaussian.Basic.mul_comm point.q point.p)
    _ = point.p * (point.q * point.p⁻¹) := Gaussian.Basic.mul_assoc _ _ _

/-- Locate every valid physical projective ordinate in the original indexed atlas.

The affine zero uses the original square selection. Every nonzero
numerator uses the original reciprocal selector, including the zero
denominator at infinity. The returned incidence and local clocks
certify the supplied homogeneous point without normalizing it in the result.
-/
def locateProjectiveFace (saved : LinearCharts curve degree) (point : GaussianLine)
    (valid : HasNonzeroCoordinate point) : saved.FaceLocation point := by
  if zero : point.p = 0 then
    have lower : -saved.radius ≤ 0 :=
      (Rat.Fraction.Order.Arithmetic.neg_lt_neg_direct saved.radius_positive).le
    have inside : (Box.symmetric saved.radius saved.radius_positive.le).Contains (0 : Canonical) :=
      ⟨lower, saved.radius_positive.le, lower, saved.radius_positive.le⟩
    let selected := locateInside saved.radius saved.radius_positive 0 inside
    have same : (Proj.affine (0 : Canonical) : GaussianLine).Equivalent point := by
      change (0 : Canonical) * point.q = point.p * 1
      exact (Gaussian.Basic.zero_mul _).trans
        (zero.symm.trans (Gaussian.Basic.mul_one _).symm)
    exact (finiteLocation saved selected).transport same (affine_hasNonzeroCoordinate 0) valid
  else
    let selected := saved.locateReciprocalFace (point.q / point.p)
    exact selected.transport (reciprocal_representation point zero)
      (Or.inl (show (1 : Canonical) ≠ 0 by decide)) valid

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts
