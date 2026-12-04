module

import Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid.ChordCover

/-! Arbitrary-input client for the original physical-grid chord cover. -/

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Gaussian.Basic (Canonical)
open Purelib.Geometry.Plane (Quadrant)
open Purelib.Geometry.Rational (Box)
open Purelib.Geometry.Rational.Box.PolynomialBoundary.Tagged (Mesh)
open Purelib.Geometry.Space.Sphere.Stereographic.Sector.PhysicalGrid

example {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    (point : Canonical) (inside : Box.unit.Contains point) (onChord : point.re + point.im = 1) :
    ∃ box ∈ reading.chordCover, box.Contains point :=
  reading.chordCover_contains point inside onChord

example {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    {mesh : Mesh Box.unit} {source : Canonical → Rational} (observation : Mesh.Observation mesh source)
    (index : Fin observation.samples.length)
    (crossing : (observation.samples.get index).box.xLower + (observation.samples.get index).box.yLower ≤ 1 ∧
      1 ≤ (observation.samples.get index).box.xUpper + (observation.samples.get index).box.yUpper) :
    Mesh.meetsCover (observation.samples.get index).box reading.chordCover = true :=
  reading.sample_meets_chordCover observation index crossing

example {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    {mesh : Mesh Box.unit} {source : Canonical → Rational} (observation : Mesh.Observation mesh source)
    {extra : Rational} (positive : 0 < extra)
    (fine : mesh.Fine (Mesh.coverMargin reading.chordCover extra ^ 2)) :
    ((observation.boundarySamples reading.chordCover).map Mesh.Sample.weight).sum ≤
      (3 : Rational) / ((2 ^ depth : Nat) : Rational) + extra :=
  reading.chordCover_boundarySamples_requested observation positive fine

example {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth) :
    Mesh.meetsCover (⟨0, 0, 1, 1, by decide, by decide⟩ : Box) reading.chordCover = true :=
  reading.chordCover_meets _ ⟨by decide, by decide, by decide, by decide⟩ (by decide)

example {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    {mesh : Mesh Box.unit} {source : Canonical → Rational} (observation : Mesh.Observation mesh source)
    {margin : Rational} (nonnegative : 0 ≤ margin) (fine : mesh.Fine (margin ^ 2)) :
    ((observation.boundarySamples reading.chordCover).map Mesh.Sample.weight).sum ≤
      (3 : Rational) * ((2 ^ depth : Nat) : Rational) *
        (1 / ((2 ^ depth : Nat) : Rational) + 2 * margin) ^ 2 :=
  reading.chordCover_boundarySamples_explicit observation nonnegative fine

example {quarter : Quadrant} {depth : Nat} (reading : Reading quarter depth)
    {mesh : Mesh Box.unit} {source : Canonical → Rational} (observation : Mesh.Observation mesh source)
    (fine : mesh.Fine ((1 / (((2 ^ depth : Nat) : Rational) ^ 2)) ^ 2)) :
    ((observation.boundarySamples reading.chordCover).map Mesh.Sample.weight).sum ≤
      (27 : Rational) / ((2 ^ depth : Nat) : Rational) :=
  reading.chordCover_boundarySamples_dyadic observation fine
