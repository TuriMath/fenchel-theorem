import Mathlib

/-!
# Fenchel's theorem: plane curves as maps `ℝ → ℂ` (Euler, helper definitions)

The equality case of Fenchel's theorem is proved for plane curves written in complex
coordinates, then transferred to curves in a plane of `ℝ³`.
-/

open scoped ContDiff

namespace TuriMath.FenchelTheorem.Plane

/-- Unit tangent of a plane curve. -/
noncomputable def utan (z : ℝ → ℂ) (t : ℝ) : ℂ := (‖deriv z t‖⁻¹ : ℝ) • deriv z t

/-- Total absolute curvature of a plane curve over `[0, L]`: the length of its unit tangent. -/
noncomputable def totalC (z : ℝ → ℂ) (L : ℝ) : ℝ := ∫ t in (0 : ℝ)..L, ‖deriv (utan z) t‖

/-- A smooth, regular, `L`-periodic plane curve. -/
structure Closed (z : ℝ → ℂ) (L : ℝ) : Prop where
  pos : 0 < L
  smooth : ContDiff ℝ ∞ z
  regular : ∀ t, deriv z t ≠ 0
  periodic : Function.Periodic z L

/-- Convex plane curve, in complex coordinates: simple on one period and its image is the
boundary of a convex region with nonempty interior. -/
def IsConvexC (z : ℝ → ℂ) (L : ℝ) : Prop :=
  Set.InjOn z (Set.Ico 0 L) ∧
    ∃ C : Set ℂ, Convex ℝ C ∧ (interior C).Nonempty ∧ frontier C = Set.range z

end TuriMath.FenchelTheorem.Plane
