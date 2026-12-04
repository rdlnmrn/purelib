module

public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Winding.Interior.Cut
public import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.Region
import Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing.SourceTriangle
import Purelib.Data.Rat.Fraction.Order.Arithmetic
import Purelib.Tactic.Ring

/-! # Physical separation of the original strict face images -/

namespace Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Data.Rat.Fraction.Order
open Purelib.Geometry.Plane (Point)
open Purelib.Topology.Surface.Triangulation (Corner)

variable {bankCount vertexCount : Nat} {strips : Fin bankCount → GraphStrip}
  {cuts : Fin bankCount → List Rational} {points : Fin vertexCount → Point Rational}
  {layout : Sewing strips cuts points} {identifications : layout.Identifications}

/-- The actual image of a strict source-triangle point belongs to its original bank's strict physical interior. -/
public theorem StrictSourceImage.interior {corner : Corner layout.triangulation} {physical : Point Rational}
    (sample : StrictSourceImage corner physical) : Interior (strips (layout.source corner.face).1) physical := by
  let bank := (layout.source corner.face).1
  let strip := strips bank
  let point := sample.val.point
  have source := layout.sourceInterior_bounds corner sample.val
  have horizontal : strip.horizontal.Contains point.x := ⟨source.1.le, source.2.1.le⟩
  let lower := strip.lowerAt point.x
  let upper := strip.upperAt point.x
  have height : 0 < upper - lower := Arithmetic.sub_pos_direct ((layout.regular bank).ordered _ horizontal)
  have image := (GraphStrip.forward_eval (layout.regular bank) point horizontal).symm.trans sample.property
  refine image ▸ ⟨source.1, source.2.1, ?_, ?_⟩
  · have positive := Arithmetic.mul_pos_direct source.2.2.1 height
    exact (show lower = lower + 0 by ring1).trans_lt
      (Arithmetic.add_lt_add_left_direct positive lower)
  · have before := Arithmetic.mul_lt_mul_of_pos_right_direct source.2.2.2 height
    exact (Arithmetic.add_lt_add_left_direct before lower).trans_eq (by ring1)

/-- Accepted bank interiors separate the actual strict source images in two different original banks. -/
public theorem Region.strictImages_different_banks {prepared : layout.Preparation identifications}
    {inside : Point Rational → Prop} (region : Region prepared inside)
    (first last : Corner layout.triangulation)
    (different : (layout.source first.face).1 ≠ (layout.source last.face).1) (physical : Point Rational)
    (firstSample : StrictSourceImage first physical) (lastSample : StrictSourceImage last physical) : False :=
  region.disjoint _ _ different physical firstSample.interior lastSample.interior

/-- An accepted region separates all strict original face images, including faces in the same bank.

Distinct banks use the original physical disjointness. Inside one bank,
the original inverse chart identifies the two source coordinates. The
ordered slab intervals and the two original diagonal inequalities then
exclude the same strict source point in different original faces.
-/
public theorem Region.strictImagesDisjoint {prepared : layout.Preparation identifications}
    {inside : Point Rational → Prop} (region : Region prepared inside) : StrictImagesDisjoint layout := by
  intro first last different physical firstSample lastSample
  by_cases sameBank : (layout.source first.face).1 = (layout.source last.face).1
  · let bank := (layout.source first.face).1
    let strip := strips bank
    have firstBounds := layout.sourceInterior_bounds first firstSample.val
    have lastBounds := layout.sourceInterior_bounds last lastSample.val
    have firstInside : strip.box.Contains ⟨firstSample.val.point.x, firstSample.val.point.y⟩ :=
      ⟨firstBounds.1.le, firstBounds.2.1.le, firstBounds.2.2.1.le, firstBounds.2.2.2.le⟩
    have lastInside : (strips (layout.source last.face).1).box.Contains
        ⟨lastSample.val.point.x, lastSample.val.point.y⟩ :=
      ⟨lastBounds.1.le, lastBounds.2.1.le, lastBounds.2.2.1.le, lastBounds.2.2.2.le⟩
    have lastOriginal : strip.box.Contains ⟨lastSample.val.point.x, lastSample.val.point.y⟩ :=
      Eq.ndrec (motive := fun index => (strips index).box.Contains
        ⟨lastSample.val.point.x, lastSample.val.point.y⟩) lastInside sameBank.symm
    have firstImage : strip.forward.eval firstSample.val.point = physical := firstSample.property
    have lastImage : strip.forward.eval lastSample.val.point = physical :=
      Eq.ndrec (motive := fun index => (strips index).forward.eval lastSample.val.point = physical)
        lastSample.property sameBank.symm
    have original := (GraphStrip.chart (layout.regular bank)).coordinates_unique firstInside lastOriginal
      (firstImage.trans lastImage.symm)
    exact layout.sourceInterior_disjoint different sameBank firstSample.val lastSample.val original
  · exact region.strictImages_different_banks first last sameBank physical firstSample lastSample

end Purelib.Geometry.Surfaces.Atlas.GraphStrip.Slabs.Sewing
