module

public import Purelib.Geometry.Space.Tetrahedron.Fiber.Section.ZeroSupport
public import Purelib.Geometry.Surfaces.Implicit.Tetrahedron.Partition.HomotopyCellZeroFacet
import Purelib.Data.Fin

/-! # Original zero vertices and original edge roots of a checked homotopy cell -/

namespace Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.LeafParents

open Purelib.Data.Fin (divNat)
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Space (Box)
open Purelib.Geometry.Space.Box.Partition (CommonRefinement)
open Purelib.Geometry.Space.Box.Partition.Tetrahedra (CheckedFaces Index)
open Purelib.Geometry.Space.Tetrahedron (Barycentric)
open Purelib.Polynomial.Multivariate (Sparse)

variable {box : Box} {first last : box.Partition} {equation : Sparse Rational 3}
  {source : SectionVolume equation first} {target : SectionVolume equation last}
  {shared : CommonRefinement first last} {saved : Samples source target shared}
  {cell : Index shared.partition}

/-- Compute the exact finite zero support of a checked common point.

Both original samples are read at the actual contained weighted point.
The returned coefficients use only original common zero vertices and
strict crossings on original common edges, including when an original
edge or facet already lies on the interpolated zero surface.
-/
public def zeroSupport (ready : LeafParents saved (divNat cell)) (proper : box.Proper)
    (firstFaces : CheckedFaces first) (lastFaces : CheckedFaces last) (weights : Barycentric) (time : Rational)
    (zero : let point := Parent.pointAt (saved.cellCorners cell) weights
      let inside := saved.pointAt_inside cell weights
      value (source.affineValue (ready.firstAt proper point inside))
        (target.affineValue (ready.lastAt proper point inside)) time = 0) :
    Barycentric.ZeroCombination weights (saved.cornerValue cell time) :=
  Barycentric.ZeroCombination.build weights (saved.cornerValue cell time)
    ((ready.value_at cell proper firstFaces lastFaces weights time).symm.trans zero)

/-- The exact finite original vertex and edge support reconstructs a truly zero sampled value. -/
public theorem zero_of_support (ready : LeafParents saved (divNat cell)) (proper : box.Proper)
    (firstFaces : CheckedFaces first) (lastFaces : CheckedFaces last) (weights : Barycentric) (time : Rational)
    (support : Barycentric.ZeroCombination weights (saved.cornerValue cell time)) :
    let point := Parent.pointAt (saved.cellCorners cell) weights
    let inside := saved.pointAt_inside cell weights
    value (source.affineValue (ready.firstAt proper point inside))
      (target.affineValue (ready.lastAt proper point inside)) time = 0 :=
  (ready.value_at cell proper firstFaces lastFaces weights time).trans support.zero

end Purelib.Geometry.Surfaces.Implicit.SectionVolume.Homotopy.Samples.LeafParents
