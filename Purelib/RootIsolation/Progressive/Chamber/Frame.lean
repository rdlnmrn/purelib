module
meta import Purelib.Elab.ConstructiveInjectivity
import Purelib.RootIsolation.Owner.Local.Basic
public import Purelib.Polynomial.Dense.Gaussian.Coefficient.Monic
public import Purelib.Polynomial.Dense.Gaussian.Bounds.RootRadius.Box
public import Purelib.RootIsolation.Owner.Family.Basic
public import Purelib.RootIsolation.Track.Basic
public import Purelib.RootIsolation.FTA.Squarefree.Input
import Purelib.Data.Gaussian.Basic
import Purelib.Geometry.Rational.Box.Separation
import Purelib.Polynomial.Dense.Basic

open Purelib.Data

open Purelib.Polynomial

open Purelib.RootIsolation

/-! Exact frames of degree-many isolated owners for monic squarefree polynomials. -/

namespace Purelib.RootIsolation.Progressive.Chamber.Frame

open Dense.Gaussian.Coefficient (Monic)

set_option genInjectivity false in
/-- Complete degree-indexed isolated owners of the exact monic reference polynomial. -/
public structure Certificate (reference : Monic) where
  /-- The displayed degree admits at least two owners. -/
  degreeAtLeastTwo : 2 ≤ reference.degree
  /-- The retained squarefree certificate of the original polynomial. -/
  squarefree : Dense.Gaussian.Squarefree.Basic.SquarefreeCertificate reference.polynomial
  /-- The original isolated owners at every displayed index. -/
  owners : Owner.Family.Basic.OwnerFamily reference.polynomial reference.degree
  /-- Any separated family of tracks in the original support is bounded by the displayed degree. -/
  referenceMaximality : ∀ {familyCount : Nat}
    (family : Fin familyCount → Track.Basic.WindingOneTrack reference.polynomial
      (Dense.Gaussian.Bounds.RootRadius.Box.largeSquareBox reference.polynomial)),
    (∀ left right, left ≠ right →
      (family left).initial.box.Separated (family right).initial.box) →
    familyCount ≤ reference.degree

constructive_injectivity Certificate

set_option genInjectivity false in
/-- An exact monic reference and its original squarefree isolated-owner certificate. -/
public structure ChamberFrame where
  /-- Descending rational coefficients of the monic reference. -/
  reference : Monic
  /-- The degree-many original owner boxes and their certificates. -/
  chamber : Certificate reference

constructive_injectivity ChamberFrame

namespace ChamberFrame

/-- The degree of the frame's retained monic reference. -/
public abbrev degree (frame : Progressive.Chamber.Frame.ChamberFrame) : Nat := frame.reference.degree
/-- A degree-bounded index of the original chamber frame. -/
public abbrev Index (frame : Progressive.Chamber.Frame.ChamberFrame) := Fin frame.degree

/-- Read the exact polynomial of the retained monic reference. -/
@[expose] public def polynomial (frame : Progressive.Chamber.Frame.ChamberFrame) : (Dense.Basic.DensePolynomial
  Gaussian.Basic.Canonical) :=
  frame.reference.polynomial

/-- Read the original isolated owner at the supplied chamber index. -/
@[expose] public def owner (frame : Progressive.Chamber.Frame.ChamberFrame) (index : frame.Index) :
    Owner.Local.Basic.LocalOwner frame.polynomial :=
  frame.chamber.owners.owner index

/-- Distinct original chamber indices have positively separated owner boxes. -/
public theorem pairwiseSeparated (frame : Progressive.Chamber.Frame.ChamberFrame)
    (left right : frame.Index) (different : left ≠ right) :
    (frame.owner left).box.Separated (frame.owner right).box :=
  frame.chamber.owners.pairwiseSeparated left right different

/-- The original chamber admits its same exact displayed polynomial as a squarefree input.

The retained squarefree certificate and original table degree supply the input
without another isolation or coefficient producer.
-/
public def input (frame : ChamberFrame) : FTA.Squarefree.Input frame.polynomial where
  squarefree := frame.chamber.squarefree
  degreeAtLeastTwo := by
    change 2 ≤ frame.reference.polynomial.natDegree
    rewrite [frame.reference.polynomial_natDegree]
    exact frame.chamber.degreeAtLeastTwo

end ChamberFrame

end Purelib.RootIsolation.Progressive.Chamber.Frame
