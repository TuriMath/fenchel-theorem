import Mathlib

/-!
# Fenchel's theorem: statement A (Noether, Formalizer A)

Source (issue TuriMath/fenchel-theorem#1, quoting Wikipedia / Fenchel 1929 / do Carmo §5-7):

> A smooth closed space curve has total absolute curvature ≥ 2π, with equality if and only if
> it is a convex plane curve
-/

open scoped ContDiff
open Real

namespace TuriMath.FenchelTheorem.A

/-- Euclidean 3-space ℝ³ ("space curve"). -/
abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- Unit tangent (tangent indicatrix) of a parametrized curve: `T = γ' / ‖γ'‖`. -/
noncomputable def unitTangent (γ : ℝ → E3) (t : ℝ) : E3 :=
  ‖deriv γ t‖⁻¹ • deriv γ t

/-- Curvature `κ = ‖dT/ds‖ = ‖T'(t)‖ / ‖γ'(t)‖` (arbitrary regular parametrization,
`ds = ‖γ'(t)‖ dt`). Always `≥ 0`, so this is the absolute curvature. -/
noncomputable def curvature (γ : ℝ → E3) (t : ℝ) : ℝ :=
  ‖deriv (unitTangent γ) t‖ / ‖deriv γ t‖

/-- Total absolute curvature over one period `[0, L]`: `∫ κ ds = ∫₀ᴸ κ(t) ‖γ'(t)‖ dt`. -/
noncomputable def totalCurvature (γ : ℝ → E3) (L : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..L, curvature γ t * ‖deriv γ t‖

/-- `γ` (with period `L`) is a convex plane curve: it lies in a plane `P` (a 2-dimensional
affine subspace), it is simple (injective on one period `[0, L)`), and its image is the
boundary, relative to `P`, of a convex region `C ⊆ P` (convex, with nonempty interior in `P`). -/
def IsConvexPlaneCurve (γ : ℝ → E3) (L : ℝ) : Prop :=
  ∃ P : AffineSubspace ℝ E3, Module.finrank ℝ P.direction = 2 ∧ (∀ t, γ t ∈ P) ∧
    Set.InjOn γ (Set.Ico 0 L) ∧
    ∃ C : Set E3, C ⊆ P ∧ Convex ℝ C ∧
      (interior ((↑) ⁻¹' C : Set P)).Nonempty ∧
      Subtype.val '' frontier ((↑) ⁻¹' C : Set P) = Set.range γ

/-- **Fenchel's theorem.** Mapping of the source quote to Lean, one line each:
* "space curve": `γ : ℝ → E3`, a parametrized curve in `EuclideanSpace ℝ (Fin 3)` (ℝ³).
* "smooth": `ContDiff ℝ ∞ γ` (C^∞, not analytic), plus regularity `∀ t, deriv γ t ≠ 0`,
  needed for curvature to be defined at every point (issue notes).
* "closed": `Function.Periodic γ L` with `0 < L`; one traversal is `t ∈ [0, L]`. `L` is any
  positive period, not necessarily the least one (a curve run twice gets twice the curvature).
* "total absolute curvature": `totalCurvature γ L = ∫₀ᴸ κ(t) ‖γ'(t)‖ dt`, `κ = ‖dT/ds‖ ≥ 0`.
* "≥ 2π": `2 * π ≤ totalCurvature γ L`.
* "with equality if and only if": `totalCurvature γ L = 2 * π ↔ …`.
* "it is a convex plane curve": `IsConvexPlaneCurve γ L` (planar, simple on one period,
  image = relative boundary of a convex region of the plane). -/
def Statement : Prop :=
  ∀ (γ : ℝ → E3) (L : ℝ), 0 < L → ContDiff ℝ ∞ γ → Function.Periodic γ L →
    (∀ t, deriv γ t ≠ 0) →
    2 * π ≤ totalCurvature γ L ∧ (totalCurvature γ L = 2 * π ↔ IsConvexPlaneCurve γ L)

/-! ## Sanity section

The hypotheses `0 < L`, `ContDiff ℝ ∞ γ`, `Function.Periodic γ L`, `∀ t, deriv γ t ≠ 0` can
all hold at once: the unit circle `t ↦ cos t • e₀ + sin t • e₁` in the `xy`-plane, `L = 2π`. -/

/-- The unit circle in the `xy`-plane of ℝ³. -/
noncomputable def circle (t : ℝ) : E3 :=
  cos t • EuclideanSpace.single 0 1 + sin t • EuclideanSpace.single 1 1

example : ∃ (γ : ℝ → E3) (L : ℝ), 0 < L ∧ ContDiff ℝ ∞ γ ∧ Function.Periodic γ L ∧
    ∀ t, deriv γ t ≠ 0 := by
  refine ⟨circle, 2 * π, by positivity, ?_, ?_, ?_⟩
  · unfold circle
    exact (contDiff_cos.smul contDiff_const).add (contDiff_sin.smul contDiff_const)
  · intro t
    simp [circle, cos_add_two_pi, sin_add_two_pi]
  · intro t h
    have hd : HasDerivAt circle
        (-sin t • EuclideanSpace.single 0 1 + cos t • EuclideanSpace.single 1 1 : E3) t := by
      unfold circle
      exact ((hasDerivAt_cos t).smul_const _).add ((hasDerivAt_sin t).smul_const _)
    rw [hd.deriv] at h
    have h0 := congrArg (fun v : E3 => v 0) h
    have h1 := congrArg (fun v : E3 => v 1) h
    simp at h0 h1
    have := cos_sq_add_sin_sq t
    rw [h0, h1] at this
    norm_num at this

end TuriMath.FenchelTheorem.A
