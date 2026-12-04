module

import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.Integral

/-! # Original integral bank dissection consumer -/

namespace TestPurelib.Geometry.SphereIntegralDissection

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.Integral
open Purelib.Geometry.Surfaces.Atlas (CellBoundary CellPreimage)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3

/-- An original triangle boundary preimage reads the physical center. -/
example {face : Fin 8} {ambient : Vector3 Rational}
    (saved : CellPreimage Cells.position faceOf boxes (Cells.Dissection.cellMaps triangles caps) word face ambient)
    (branch : saved.1 = (face, 0))
    (boundary : ¬ Box.unit.StrictContains ⟨saved.2.val.x, saved.2.val.y⟩)
    (zero : saved.2.val.x = 0) : ambient = Cells.position face ⟨0, 0⟩ :=
  (triangle_boundary saved branch boundary).2.1 zero

/-- An original cap boundary preimage reads the actual prepared outer arc. -/
example {face : Fin 8} {ambient : Vector3 Rational}
    (saved : CellPreimage Cells.position faceOf boxes (Cells.Dissection.cellMaps triangles caps) word face ambient)
    (branch : saved.1 = (face, 1))
    (boundary : ¬ Box.unit.StrictContains ⟨saved.2.val.x, saved.2.val.y⟩)
    (outer : saved.2.val.x = 1) : ambient = Cells.position face
      (Cells.Integral.boundaries.point (Cells.quadrant face) 1 saved.2.val.y) :=
  (cap_boundary saved branch boundary).2.2.1 outer

/-- A genuinely retained original inverse has multiplicity one under supplied regularity. -/
example (face : Fin 8) (ambient : Vector3 Rational) (inside : Cells.Region face ambient)
    (inverse : Sector.Dissection.Parameters Cells.Integral.boundaries (Cells.quadrant face)
      (Cells.coordinates face ambient))
    (regular : ∀ index, ¬ CellBoundary Cells.position faceOf boxes
      (Cells.Dissection.cellMaps triangles caps) word index ambient) :
    (selected face ambient inside inverse).signedOccurrenceCount expressions = 1 :=
  multiplicity_one (selected face ambient inside inverse) regular

/-- Supplied boundary decisions classify the same retained preimage without inventing an inverse. -/
example {face : Fin 8} {ambient : Vector3 Rational}
    (saved : CellPreimage Cells.position faceOf boxes (Cells.Dissection.cellMaps triangles caps) word face ambient)
    (decisions : ∀ index, Decidable (CellBoundary Cells.position faceOf boxes
      (Cells.Dissection.cellMaps triangles caps) word index ambient)) :
    saved.signedOccurrenceCount expressions = 1 ∨
      ∃ index, CellBoundary Cells.position faceOf boxes (Cells.Dissection.cellMaps triangles caps) word index ambient :=
  classify saved decisions

/-- Each original ordered occurrence reads its own retained programme pair. -/
example (face : Fin 8) :
    [program (face, 0), program (face, 1)] = [triangleProgram face, capProgram face] :=
  program_pair face

end TestPurelib.Geometry.SphereIntegralDissection
