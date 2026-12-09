module

public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Height.Inspection
public import Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Chart
public import Purelib.Data.Fin.Bijection.Basic
import Purelib.Algebra.FiniteSum.Bijection
import Purelib.Algebra.FiniteSum.Fin
import Purelib.Tactic.Ring

/-! The rational projective Gauss degree and its oriented half-degree. -/

namespace Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named

open Purelib.Data renaming Vector → VectorData
open Purelib.Data.Rat.Fraction (Rational)
open Purelib.Geometry.Plane (Point)
open Purelib.Geometry.Space (Box)
open Purelib.LinearAlgebra.Coordinates3 renaming Vector → Vector3
open Purelib.Polynomial.Multivariate (Sparse)
open Purelib.Topology.Polygon
open Purelib.Topology.Surface.Triangulation (Gluing LinkOrder Manifold)
open Purelib.Algebra.FiniteSum.Fin (sumFin_bijection sumFin_congr)

variable {equation : Sparse Rational 3} {ray : Point Rational} {box : Box}
  {system : NormalEquations equation ray} {partition : box.Partition}
  {vertexCount faceCount : Nat} {owner : Stokes.Triangulation vertexCount faceCount}
  {orders : VectorData (LinkOrder owner) vertexCount} {points : Fin vertexCount → Vector3 Rational}

/-- The projective Gauss-map count combines both orientations of the original ray. -/
@[expose] public def projectiveDegree (census : Named system partition) : Int :=
  census.signedCount true + census.signedCount false

/-- The checked rational projective Gauss-map degree equals the original mesh Euler characteristic. -/
public theorem HeightReceipt.projectiveDegree_eq_euler {census : Named system partition}
    {gluing : Gluing owner} (receipt : HeightReceipt census orders points) (surface : Manifold gluing orders) :
    census.projectiveDegree = owner.eulerCharacteristic :=
  receipt.euler surface

/-- A finite antipodal correspondence matches both signed contributions on every original leaf. -/
public theorem orientedCount_eq_of_antipodal {census : Named system partition}
    (flip : Purelib.Data.Fin.Bijection partition.leaves.length partition.leaves.length)
    (signs : ∀ index, census.contribution index true = census.contribution (flip.forward index) false) :
    census.signedCount true = census.signedCount false := by
  rw [census.signedCount_eq_sum, census.signedCount_eq_sum]
  exact (sumFin_congr signs).trans (sumFin_bijection flip (fun index => census.contribution index false))

/-- With certified antipodal balance, twice the oriented Gauss degree equals the Euler characteristic. -/
public theorem HeightReceipt.twice_orientedDegree_eq_euler {census : Named system partition}
    {gluing : Gluing owner} (receipt : HeightReceipt census orders points) (surface : Manifold gluing orders)
    (balance : census.signedCount true = census.signedCount false) :
    2 * census.signedCount true = owner.eulerCharacteristic := by
  have euler := receipt.euler surface
  rw [← balance] at euler
  exact (show 2 * census.signedCount true =
    census.signedCount true + census.signedCount true by ring1).trans euler

/-- An original mesh receipt and a certified antipodal path give the oriented Euler identity. -/
public theorem HeightReceipt.twice_orientedDegree_eq_euler_of_path {physical : box.Partition}
    {chart : Chart equation physical} {gluing : Gluing owner}
    (receipt : HeightReceipt chart.census orders points) (surface : Manifold gluing orders)
    (path : Chart.Path chart chart.antipode) :
    2 * chart.census.signedCount true = owner.eulerCharacteristic :=
  receipt.twice_orientedDegree_eq_euler surface path.antipodal_balance

end Purelib.Geometry.Surfaces.Implicit.GaussMap.Census.Named
