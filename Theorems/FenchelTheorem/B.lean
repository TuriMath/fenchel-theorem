import Mathlib

/-!
# Fenchel's theorem — statement B (Gauss, blind formalizer)

Source (issue TuriMath/fenchel-theorem#1, Wikipedia "Fenchel's theorem"; Fenchel 1929; do Carmo §5-7):
> A smooth closed space curve has total absolute curvature ≥ 2π, with equality if and only if it is a
> convex plane curve

B uses the elementary, coordinate formulas of classical calculus: a space curve is a map `γ : ℝ → ℝ³`
with `ℝ³ = Fin 3 → ℝ`, lengths are `√(v ⬝ᵥ v)`, and curvature is the textbook formula
`κ = |γ' × γ''| / |γ'|³`, integrated against arc length `ds = |γ'| dt`.

## Mapping, one line per part of the source
* "space curve"                 ↦ `γ : ℝ → (Fin 3 → ℝ)` (coordinates in ℝ³, Euclidean length `len`).
* "smooth"                      ↦ `ContDiff ℝ ∞ γ` (C^∞), plus regular: `∀ t, deriv γ t ≠ 0`, so κ is defined everywhere.
* "closed"                      ↦ `0 < T` and `Function.Periodic γ T` (any period, not necessarily the least).
* "total absolute curvature"    ↦ `totalCurvature γ T = ∫ t in 0..T, |γ' × γ''| / |γ'|²`
                                  (= ∫ κ ds with κ = |γ'×γ''|/|γ'|³ and ds = |γ'| dt), over one period.
* "≥ 2π"                        ↦ `2 * π ≤ totalCurvature γ T`.
* "equality if and only if"     ↦ `totalCurvature γ T = 2 * π ↔ IsConvexPlaneCurve γ T`.
* "plane curve"                 ↦ the image lies in the plane `{p + a•u + b•v}` with `u × v ≠ 0` (u, v independent).
* "convex"                      ↦ the image is exactly the boundary (`frontier`, in plane coordinates `ℝ × ℝ`)
                                  of a convex set `K ⊆ ℝ × ℝ` with nonempty interior (a convex region).
* (simple, per issue notes)     ↦ `Set.InjOn γ (Set.Ico 0 T)`: traversed exactly once in the period `T`.
-/

namespace TuriMath.FenchelTheorem.B

open Real Matrix
open scoped ContDiff

/-- Euclidean length of a vector of ℝ³, written out: `|v| = √(v₀² + v₁² + v₂²)`. -/
noncomputable def len (v : Fin 3 → ℝ) : ℝ := Real.sqrt (v ⬝ᵥ v)

/-- Total absolute curvature over `[0, T]`: `∫₀ᵀ |γ'(t) × γ''(t)| / |γ'(t)|² dt`, i.e. `∫ κ ds`
with `κ = |γ' × γ''| / |γ'|³` and `ds = |γ'| dt`. -/
noncomputable def totalCurvature (γ : ℝ → Fin 3 → ℝ) (T : ℝ) : ℝ :=
  ∫ t in (0 : ℝ)..T, len (crossProduct (deriv γ t) (deriv (deriv γ) t)) / (deriv γ t ⬝ᵥ deriv γ t)

/-- `γ`, with period `T`, is a convex plane curve: simple on one period, and its image is the boundary
of a convex region of some plane `{p + a • u + b • v : a, b ∈ ℝ}` of ℝ³. -/
def IsConvexPlaneCurve (γ : ℝ → Fin 3 → ℝ) (T : ℝ) : Prop :=
  Set.InjOn γ (Set.Ico 0 T) ∧
  ∃ (p u v : Fin 3 → ℝ) (K : Set (ℝ × ℝ)),
    crossProduct u v ≠ 0 ∧ Convex ℝ K ∧ (interior K).Nonempty ∧
    Set.range γ = (fun q : ℝ × ℝ => p + q.1 • u + q.2 • v) '' frontier K

/-- **Fenchel's theorem** (statement B). -/
def Statement : Prop :=
  ∀ (γ : ℝ → Fin 3 → ℝ) (T : ℝ),
    ContDiff ℝ ∞ γ → (∀ t, deriv γ t ≠ 0) → 0 < T → Function.Periodic γ T →
      2 * π ≤ totalCurvature γ T ∧ (totalCurvature γ T = 2 * π ↔ IsConvexPlaneCurve γ T)

/-! ## Sanity section -/

/-- The unit circle in the plane `z = 0`: `t ↦ (cos t, sin t, 0)`. -/
noncomputable def circle (t : ℝ) : Fin 3 → ℝ := ![Real.cos t, Real.sin t, 0]

lemma circle_hasDerivAt (t : ℝ) :
    HasDerivAt circle ![-Real.sin t, Real.cos t, 0] t := by
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> simp [circle]
  · exact Real.hasDerivAt_cos t
  · exact Real.hasDerivAt_sin t
  · exact hasDerivAt_const t (0 : ℝ)

lemma deriv_circle : deriv circle = fun t => ![-Real.sin t, Real.cos t, 0] :=
  funext fun t => (circle_hasDerivAt t).deriv

lemma deriv_deriv_circle : deriv (deriv circle) = fun t => ![-Real.cos t, -Real.sin t, 0] := by
  rw [deriv_circle]
  funext t
  apply HasDerivAt.deriv
  rw [hasDerivAt_pi]
  intro i
  fin_cases i <;> simp
  · exact (Real.hasDerivAt_sin t).neg
  · exact Real.hasDerivAt_cos t
  · exact hasDerivAt_const t (0 : ℝ)

lemma circle_contDiff : ContDiff ℝ ∞ circle := by
  rw [contDiff_pi]
  intro i
  fin_cases i <;> simp [circle]
  · exact Real.contDiff_cos
  · exact Real.contDiff_sin
  · exact contDiff_const

lemma circle_regular (t : ℝ) : deriv circle t ≠ 0 := by
  rw [deriv_circle]
  intro h
  have h0 := congrFun h 0
  have h1 := congrFun h 1
  simp at h0 h1
  have := Real.sin_sq_add_cos_sq t
  rw [h0, h1] at this
  norm_num at this

lemma circle_periodic : Function.Periodic circle (2 * π) := by
  intro t
  simp [circle, Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- All hypotheses of `Statement` hold at once (for the unit circle, period `2π`). -/
example : ContDiff ℝ ∞ circle ∧ (∀ t, deriv circle t ≠ 0) ∧ 0 < 2 * π ∧
    Function.Periodic circle (2 * π) :=
  ⟨circle_contDiff, circle_regular, by positivity, circle_periodic⟩

/-- Concrete check: the curvature integrand of the unit circle is `1` everywhere, so
its total curvature is exactly `2π` — the equality case. -/
example : totalCurvature circle (2 * π) = 2 * π := by
  have h : ∀ t, len (crossProduct (deriv circle t) (deriv (deriv circle) t)) /
      (deriv circle t ⬝ᵥ deriv circle t) = 1 := by
    intro t
    rw [deriv_deriv_circle, deriv_circle]
    simp only [len, cross_apply, dotProduct, Fin.sum_univ_three]
    simp
    have h1 : Real.sin t * Real.sin t + Real.cos t * Real.cos t = 1 := by
      nlinarith [Real.sin_sq_add_cos_sq t]
    rw [h1]
    norm_num
  simp only [totalCurvature, h]
  simp

/-- Concrete check: the circle traversed twice (period `4π`) is *not* simple on `[0, 4π)`,
so it is not a convex plane curve in the sense of `IsConvexPlaneCurve` (its total curvature is 4π). -/
example : ¬ Set.InjOn circle (Set.Ico 0 (4 * π)) := by
  intro h
  have h2 : (2 * π : ℝ) ∈ Set.Ico 0 (4 * π) := ⟨by positivity, by linarith [Real.pi_pos]⟩
  have h0 : (0 : ℝ) ∈ Set.Ico 0 (4 * π) := ⟨le_rfl, by positivity⟩
  have := h h2 h0 (by simpa using circle_periodic 0)
  linarith [Real.pi_pos]

/-- Concrete check of the cross product formula: `e₁ × e₂ = e₃`. -/
example : crossProduct ![(1 : ℝ), 0, 0] ![0, 1, 0] = ![0, 0, 1] := by
  simp [cross_apply]

/-- Concrete check of the length formula: `|(1, 2, 2)| = 3`. -/
example : len ![1, 2, 2] = 3 := by
  rw [len, show (![1, 2, 2] : Fin 3 → ℝ) ⬝ᵥ ![1, 2, 2] = 3 ^ 2 by
    simp [dotProduct, Fin.sum_univ_three]; norm_num]
  exact Real.sqrt_sq (by norm_num)

end TuriMath.FenchelTheorem.B
