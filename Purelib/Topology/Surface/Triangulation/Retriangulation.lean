module

public import Purelib.Topology.Surface.Triangulation.Subdivision
public import Purelib.Topology.Surface.Triangulation.DiagonalFlip.Gluing

/-! # Finite changes of triangulation through original occurrences

A path may enact or undo a certified subdivision and exchange an actual
interior diagonal. Every endpoint is the retained owner of its step.
-/

namespace Purelib.Topology.Surface.Triangulation

open Purelib.Topology.Polygon.Stokes (Triangulation)

set_option genInjectivity false in
/-- A finite sequence of certified changes from the original triangulation to its actual target.

Subdivision steps retain the existing occurrence paths, in either direction.
An interior exchange keeps its selected paired index and the verified
incidence of its actual transported target tables.
-/
public inductive Retriangulation {vertices faces : Nat} (original : Triangulation vertices faces) :
    {targetVertices targetFaces : Nat} → Triangulation targetVertices targetFaces → Type where
  /-- Keep the original triangulation as the zero-step endpoint. -/
  | retain : Retriangulation original original
  /-- Continue through the actual endpoint of a subdivision. -/
  | subdivide {v f nextV nextF : Nat} {previous : Triangulation v f} {target : Triangulation nextV nextF}
      (path : Retriangulation original previous) (step : Subdivision previous target) : Retriangulation original target
  /-- Continue through a coarser owner whose certified subdivision is the preceding endpoint. -/
  | coarsen {v f nextV nextF : Nat} {previous : Triangulation v f} {target : Triangulation nextV nextF}
      (path : Retriangulation original previous) (step : Subdivision target previous) : Retriangulation original target
  /-- Exchange the selected old paired occurrence and check the same transported gluing. -/
  | diagonal {v f : Nat} {previous : Triangulation v (f + 1)} {gluing : Gluing previous}
      (path : Retriangulation original previous) (checked : Incidence gluing)
      (edge : Fin previous.internalEdges.length) (targetChecked : Incidence (DiagonalFlip.gluing checked edge)) :
      Retriangulation original (DiagonalFlip.triangulation checked edge)

namespace Retriangulation

variable {vertices faces targetVertices targetFaces : Nat} {original : Triangulation vertices faces}
  {target : Triangulation targetVertices targetFaces}

/-- The finite sequence preserves the independent Euler count of the actual original triangulation. -/
public theorem euler_eq (path : Retriangulation original target) :
    target.eulerCharacteristic = original.eulerCharacteristic := by
  induction path with
  | retain => rfl
  | subdivide _ step previous => exact step.euler_eq.trans previous
  | coarsen _ step previous => exact step.euler_eq.symm.trans previous
  | diagonal _ checked edge _ previous => exact (DiagonalFlip.euler_eq checked edge).trans previous

end Retriangulation
end Purelib.Topology.Surface.Triangulation
