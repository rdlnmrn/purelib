module

import Purelib.Geometry.Triangles.Containment

/-! # Barycentric composition and closed segments -/

namespace TestPurelib.Geometry.TriangleContainmentTrans

open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Plane.Point
open Purelib.Geometry.Triangles (LiesOnTriangle)

/-- Arbitrary retained witnesses compose through their actual child vertices. -/
example (x p q r a b c : Point Rational)
    (u v w ap bp cp aq bq cq ar br cr : Rational)
    (hu : 0 ≤ u) (hv : 0 ≤ v) (hw : 0 ≤ w) (hs : u + v + w = 1)
    (hx : Affine.affineCombinationThree u p v q w r = x)
    (hap : 0 ≤ ap) (hbp : 0 ≤ bp) (hcp : 0 ≤ cp) (hsp : ap + bp + cp = 1)
    (hp : Affine.affineCombinationThree ap a bp b cp c = p)
    (haq : 0 ≤ aq) (hbq : 0 ≤ bq) (hcq : 0 ≤ cq) (hsq : aq + bq + cq = 1)
    (hq : Affine.affineCombinationThree aq a bq b cq c = q)
    (har : 0 ≤ ar) (hbr : 0 ≤ br) (hcr : 0 ≤ cr) (hsr : ar + br + cr = 1)
    (hr : Affine.affineCombinationThree ar a br b cr c = r) : LiesOnTriangle x a b c :=
  (LiesOnTriangle.ofWeights x p q r u v w hu hv hw hs hx).trans
    (LiesOnTriangle.ofWeights p a b c ap bp cp hap hbp hcp hsp hp)
    (LiesOnTriangle.ofWeights q a b c aq bq cq haq hbq hcq hsq hq)
    (LiesOnTriangle.ofWeights r a b c ar br cr har hbr hcr hsr hr)

/-- Coincident child vertices and a degenerate original triangle need no extra condition. -/
example (x p a b : Point Rational) (child : LiesOnTriangle x p p p)
    (parent : LiesOnTriangle p a b b) : LiesOnTriangle x a b b :=
  child.trans parent parent parent

/-- The segment theorem admits the first endpoint. -/
example (p q a b c : Point Rational) (hp : LiesOnTriangle p a b c)
    (hq : LiesOnTriangle q a b c) :
    LiesOnTriangle (Affine.affineCombination (1 - 0) p 0 q) a b c :=
  LiesOnTriangle.segment 0 (by decide) (by decide) hp hq

/-- The segment theorem admits the second endpoint, including coincident vertices. -/
example (p a : Point Rational) (hp : LiesOnTriangle p a a a) :
    LiesOnTriangle (Affine.affineCombination (1 - 1) p 1 p) a a a :=
  LiesOnTriangle.segment 1 (by decide) (by decide) hp hp

end TestPurelib.Geometry.TriangleContainmentTrans
