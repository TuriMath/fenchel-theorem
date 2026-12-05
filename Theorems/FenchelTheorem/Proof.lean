import Theorems.FenchelTheorem.Ineq
import Theorems.FenchelTheorem.Planarity
import Theorems.FenchelTheorem.Reduction
import Theorems.FenchelTheorem.ConvexTotal
import Theorems.FenchelTheorem.TotalConvex

/-!
# Fenchel's theorem (Euler)

* `Ineq.total_curvature_ge`: total absolute curvature `≥ 2π` (tangent indicatrix on `S²`).
* Equality ⇒ convex plane curve: `Planarity.planar_of_eq` (the curve lies in a plane),
  `Reduction.ofPlanar`/`Reduction.transfer` (complex coordinates in that plane),
  `Plane.total_convex` (monotone tangent angle ⇒ simple, and the curve is the boundary of the
  intersection of its inner tangent half-planes), `Reduction.toA` (back to `ℝ³`).
* Convex plane curve ⇒ equality: `Reduction.ofA`, `Plane.convex_total` (support lines give a
  monotone tangent angle; the polar angle around an interior point and injectivity give
  turning number `±1`).
-/

namespace TuriMath.FenchelTheorem

theorem main : A.Statement := by
  intro γ L hL hγ hper hreg
  refine ⟨Ineq.total_curvature_ge hL hγ hper hreg, ⟨fun heq => ?_, fun hconv => ?_⟩⟩
  · obtain ⟨e, he, horth⟩ := Planarity.planar_of_eq hL hγ hper hreg heq
    obtain ⟨Φ, z, hz⟩ := Reduction.ofPlanar e he horth
    obtain ⟨hc, htc⟩ := Reduction.transfer hL hγ hper hreg Φ (γ 0) z hz
    exact Reduction.toA Φ (γ 0) z hz (Plane.total_convex hc (htc ▸ heq))
  · obtain ⟨Φ, p, z, hz, hcz⟩ := Reduction.ofA hconv
    obtain ⟨hc, htc⟩ := Reduction.transfer hL hγ hper hreg Φ p z hz
    rw [htc]
    exact Plane.convex_total hc hcz

end TuriMath.FenchelTheorem
