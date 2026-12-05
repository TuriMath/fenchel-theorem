import Mathlib

/-!
# Angle lift of a unit complex curve (Euler, helper)

A `C¹` curve `T : ℝ → ℂ` with `‖T t‖ = 1` has a `C¹` angle `θ` with `T = exp (θ i)`,
`θ' = Im (conj T · T')`, and `‖T'‖ = |θ'|`. If `T` is `L`-periodic, `θ (t + L) - θ t` is a
constant multiple of `2π`.
-/

open scoped ContDiff
open Real Complex

namespace TuriMath.FenchelTheorem.Plane

/-- Angular speed of a unit complex curve. -/
noncomputable def angSpeed (T : ℝ → ℂ) (t : ℝ) : ℝ := ((starRingEnd ℂ) (T t) * deriv T t).im

lemma deriv_unit {T : ℝ → ℂ} (hT : ContDiff ℝ 1 T) (hn : ∀ t, ‖T t‖ = 1) (t : ℝ) :
    deriv T t = (angSpeed T t : ℂ) * I * T t := by
  have hd : HasDerivAt T (deriv T t) t := ((hT.differentiable one_ne_zero) t).hasDerivAt
  have hc : HasDerivAt (fun s => (starRingEnd ℂ) (T s)) ((starRingEnd ℂ) (deriv T t)) t := by
    exact (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt t hd
  have hp : HasDerivAt (fun s => T s * (starRingEnd ℂ) (T s))
      (deriv T t * (starRingEnd ℂ) (T t) + T t * (starRingEnd ℂ) (deriv T t)) t := hd.mul hc
  have h1 : (fun s => T s * (starRingEnd ℂ) (T s)) = fun _ => (1 : ℂ) := by
    funext s
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  rw [h1] at hp
  have h0 := hp.unique (hasDerivAt_const t (1 : ℂ))
  -- Re (conj T * T') = 0
  set w := (starRingEnd ℂ) (T t) * deriv T t with hw
  have hre : w.re = 0 := by
    have := congrArg Complex.re h0
    simp [hw, Complex.mul_re, Complex.conj_re, Complex.conj_im] at this ⊢
    linarith
  have hw' : w = (angSpeed T t : ℂ) * I := by
    apply Complex.ext <;> simp [angSpeed, ← hw, hre]
  have hTT : T t * (starRingEnd ℂ) (T t) = 1 := by
    rw [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]; simp
  calc deriv T t = (T t * (starRingEnd ℂ) (T t)) * deriv T t := by rw [hTT, one_mul]
    _ = T t * w := by rw [hw]; ring
    _ = (angSpeed T t : ℂ) * I * T t := by rw [hw']; ring

lemma continuous_angSpeed {T : ℝ → ℂ} (hT : ContDiff ℝ 1 T) : Continuous (angSpeed T) := by
  unfold angSpeed
  exact Complex.continuous_im.comp
    ((Complex.continuous_conj.comp hT.continuous).mul (hT.continuous_deriv le_rfl))

lemma norm_deriv_unit {T : ℝ → ℂ} (hT : ContDiff ℝ 1 T) (hn : ∀ t, ‖T t‖ = 1) (t : ℝ) :
    ‖deriv T t‖ = |angSpeed T t| := by
  rw [deriv_unit hT hn t]; simp [hn]

/-- The angle lift. -/
theorem exists_lift {T : ℝ → ℂ} (hT : ContDiff ℝ 1 T) (hn : ∀ t, ‖T t‖ = 1) :
    ∃ θ : ℝ → ℝ, (∀ t, HasDerivAt θ (angSpeed T t) t) ∧ ∀ t, T t = exp (θ t * I) := by
  have hωc := continuous_angSpeed hT
  set θ : ℝ → ℝ := fun t => arg (T 0) + ∫ s in (0 : ℝ)..t, angSpeed T s with hθ
  have hθd : ∀ t, HasDerivAt θ (angSpeed T t) t := fun t =>
    (hωc.integral_hasStrictDerivAt 0 t).hasDerivAt.const_add _
  refine ⟨θ, hθd, ?_⟩
  set F : ℝ → ℂ := fun t => T t * exp (-(θ t * I)) with hF
  have hFd : ∀ t, HasDerivAt F 0 t := by
    intro t
    have hd : HasDerivAt T (deriv T t) t := ((hT.differentiable one_ne_zero) t).hasDerivAt
    have he : HasDerivAt (fun s => exp (-((θ s : ℂ) * I)))
        (exp (-((θ t : ℂ) * I)) * (-((angSpeed T t : ℂ) * I))) t := by
      have h1 : HasDerivAt (fun s => ((θ s : ℝ) : ℂ)) (angSpeed T t : ℂ) t := (hθd t).ofReal_comp
      exact ((h1.mul_const I).neg).cexp
    have := hd.mul he
    convert this using 1
    rw [deriv_unit hT hn t]; ring
  have hconst : ∀ t, F t = F 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hFd s).differentiableAt) (fun s => (hFd s).deriv) t 0
  have hF0 : F 0 = 1 := by
    simp only [hF, hθ, intervalIntegral.integral_same, add_zero]
    have := Complex.norm_mul_exp_arg_mul_I (T 0)
    rw [hn 0] at this
    simp only [ofReal_one, one_mul] at this
    nth_rewrite 1 [← this]
    rw [← Complex.exp_add]; simp
  intro t
  have h := hconst t
  rw [hF0] at h
  simp only [hF] at h
  calc T t = T t * exp (-(θ t * I)) * exp (θ t * I) := by
        rw [mul_assoc, ← Complex.exp_add]; simp
    _ = exp (θ t * I) := by rw [h, one_mul]

/-- Periodicity of the angle lift: the turning is a constant multiple of `2π`. -/
theorem lift_periodic {T : ℝ → ℂ} {L : ℝ} (hT : ContDiff ℝ 1 T) (hper : Function.Periodic T L)
    {θ : ℝ → ℝ} (hθd : ∀ t, HasDerivAt θ (angSpeed T t) t) (hθ : ∀ t, T t = exp (θ t * I)) :
    ∃ k : ℤ, ∀ t, θ (t + L) = θ t + 2 * π * k := by
  have hdper : ∀ t, deriv T (t + L) = deriv T t := by
    intro t
    have h := deriv_comp_add_const (f := T) (a := L) (x := t)
    rw [show (fun x => T (x + L)) = T from funext hper] at h
    exact h.symm
  have hωper : ∀ t, angSpeed T (t + L) = angSpeed T t := by
    intro t; simp [angSpeed, hdper, hper t]
  have hg : ∀ t, HasDerivAt (fun s => θ (s + L) - θ s) 0 t := by
    intro t
    have h1 := (hθd (t + L)).comp_add_const t L
    have := h1.sub (hθd t)
    rw [hωper, sub_self] at this
    exact this
  have hc : ∀ t, θ (t + L) - θ t = θ (0 + L) - θ 0 := fun t =>
    is_const_of_deriv_eq_zero (fun s => (hg s).differentiableAt) (fun s => (hg s).deriv) t 0
  have he : exp (θ L * I) = exp (θ 0 * I) := by rw [← hθ, ← hθ]; simpa using hper 0
  obtain ⟨n, hn⟩ := Complex.exp_eq_exp_iff_exists_int.1 he
  refine ⟨n, fun t => ?_⟩
  have h1 := hc t
  have h2 : θ L = θ 0 + 2 * π * n := by
    have := congrArg Complex.im hn
    simp at this
    linarith
  simp at h1
  linarith

end TuriMath.FenchelTheorem.Plane
