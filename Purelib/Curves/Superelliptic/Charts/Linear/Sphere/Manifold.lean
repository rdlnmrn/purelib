module

public import Purelib.Curves.Superelliptic.Charts.Linear.Sphere
public import Purelib.Topology.Surface.Triangulation.Preparation
import Purelib.Geometry.Rational.Box.Square.Sphere.Manifold
import Purelib.Curves.Superelliptic.Basic
import Purelib.Data.Vector.Basic
import Purelib.Topology.Surface.Boundary.BoundaryCaps

/-!
# Manifold structure on the retained linear chart sphere

The original indexed triangle identity transports the original gluing
and vertex links to the same saved chart bank.
-/

public section

namespace Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts

open Purelib.Geometry.Rational.Box.Square
open Purelib.Polynomial.Dense.Gaussian.Basic.CanonicalCoefficients (CoefficientPolynomial)
open Purelib.Topology.Surface.Boundary
open Purelib.Topology.Surface.Triangulation

variable {sheets : Nat} {DegreeShape : CoefficientPolynomial → Type}
  {curve : Curve sheets DegreeShape} [Curve.Bounds curve] {degree : curve.polynomial.natDegree = 1}

/-- The exact occurrence gluing and checked vertex links of one original square-sphere bank. -/
private abbrev IndexedTopology (indexed : BoundaryCaps.Indexed Sphere.triangles) : Type :=
  (gluing : Gluing indexed.triangulation) ×
    {orders : Purelib.Data.Vector (LinkOrder indexed.triangulation) 5 // Manifold gluing orders}

/-- Retain the checked square-sphere incidence and vertex-link words as one value. -/
private def originalTopology : IndexedTopology Sphere.indexed :=
  ⟨Sphere.gluing.val, Sphere.linkOrders, Sphere.manifold⟩

/-- Prepare the manifold structure of the original indexed triangles of the saved linear charts.

The original square and fan incidences and link words are the executable
values. The saved indexed-face identity transports their types to the
already retained chart bank.
-/
def prepareTopology (saved : LinearCharts curve degree) :
    (gluing : Gluing saved.indexed.triangulation) ×
      {orders : Purelib.Data.Vector (LinkOrder saved.indexed.triangulation) 5 // Manifold gluing orders} :=
  Eq.ndrec (motive := IndexedTopology) originalTopology saved.indexed_eq.symm

/-- Transporting the original checked topology preserves its closed links. -/
private theorem transported_link_closed {indexed : BoundaryCaps.Indexed Sphere.triangles}
    (same : Sphere.indexed = indexed) (vertex : Fin 5) :
    (((Eq.ndrec (motive := IndexedTopology) originalTopology same).2.val) vertex).closed = true := by
  cases same
  exact Sphere.link_closed vertex

/-- Every original vertex of the retained chart bank reads a closed link. -/
theorem prepareTopology_link_closed (saved : LinearCharts curve degree) (vertex : Fin 5) :
    ((saved.prepareTopology.2.val) vertex).closed = true :=
  transported_link_closed saved.indexed_eq.symm vertex

/-- Read the actual saved chart corner at one signed face-side occurrence. -/
@[expose] def chartCorner (saved : LinearCharts curve degree) (occurrence : Fin 6 × Fin 3) :
    Corner saved.indexed.triangulation :=
  ⟨Fin.cast Sphere.triangles_length.symm occurrence.1, occurrence.2⟩

/-- Transport the original contact pairing along the same indexed bank identity. -/
private theorem transported_pair_mate {indexed : BoundaryCaps.Indexed Sphere.triangles}
    (same : Sphere.indexed = indexed) (pair : Sphere.SidePair) (reversed : Bool) :
    let topology := Eq.ndrec (motive := IndexedTopology) originalTopology same
    let corner := fun occurrence : Fin 6 × Fin 3 =>
      (⟨Fin.cast Sphere.triangles_length.symm occurrence.1, occurrence.2⟩ : Corner indexed.triangulation)
    topology.2.property.incidence.mate (corner (Sphere.pairOccurrence pair reversed)) =
      some (corner (Sphere.pairOccurrence pair (!reversed))) := by
  cases same
  exact Sphere.pairOccurrence_mate pair reversed

/-- The prepared manifold pairs exactly the two original signed occurrences of each chart contact. -/
theorem prepareTopology_pair_mate (saved : LinearCharts curve degree) (pair : Sphere.SidePair) (reversed : Bool) :
    saved.prepareTopology.2.property.incidence.mate (saved.chartCorner (Sphere.pairOccurrence pair reversed)) =
      some (saved.chartCorner (Sphere.pairOccurrence pair (!reversed))) :=
  transported_pair_mate saved.indexed_eq.symm pair reversed

end Purelib.Curves.Superelliptic.Charts.Infinity.LinearCharts
