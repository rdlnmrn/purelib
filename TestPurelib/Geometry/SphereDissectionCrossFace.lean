module

import Purelib.Geometry.Space.Sphere.Stereographic.Cells.Dissection.CrossFace

/-! # Ordinary-import client for original dissection cross-face separation -/

open Purelib.Geometry.Plane.Point (RationalMap)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Space.Sphere.Stereographic
open Purelib.Geometry.Space.Sphere.Stereographic.Sector (Boundaries)
open Purelib.Geometry.Surfaces.Atlas (CellFacesDisjoint)
open Purelib.RationalFunctions.Curve.RationalCurve

universe v

example {Cell : Type v} (boundaries : Boundaries)
    (triangleCell capCell : Fin 8 → Cell) (cellFace : Cell → Fin 8)
    (boxes : Cell → Box) (maps : Cell → RationalMap) (word : List Cell)
    (triangleBox : ∀ face, boxes (triangleCell face) = Box.unit)
    (capBox : ∀ face, boxes (capCell face) = Box.unit)
    (prepared : ∀ face, Turning.Prepared (boundaries.curve (Cells.quadrant face) 1) 0 1)
    (triangleOriginal : ∀ face, maps (triangleCell face) =
      Sector.Triangle.Radial.Map.ofQuadrant (Cells.quadrant face))
    (capOriginal : ∀ face, maps (capCell face) = Sector.Cap.Map.ofPrepared (prepared face))
    (classified : ∀ cell, cell ∈ word → cell = triangleCell (cellFace cell) ∨ cell = capCell (cellFace cell)) :
    CellFacesDisjoint Cells.position cellFace boxes maps word :=
  Cells.Dissection.cellFacesDisjoint boundaries triangleCell capCell cellFace boxes maps word
    triangleBox capBox prepared triangleOriginal capOriginal classified
