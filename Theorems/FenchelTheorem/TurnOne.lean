import Theorems.FenchelTheorem.PlaneBasic

/-!
# Total curvature `2π` forces turning number `±1` and monotone tangent angle (Euler, helper)
-/

open scoped ContDiff
open Real Complex

namespace TuriMath.FenchelTheorem.Plane

/-- A continuous nonnegative function with zero integral vanishes on the interval. -/
lemma eq_zero_of_integral_eq_zero {f : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hf : Continuous f)
    (h0 : ∀ t ∈ Set.Icc 0 L, 0 ≤ f t) (hi : ∫ t in (0 : ℝ)..L, f t = 0) :
    ∀ t ∈ Set.Icc 0 L, f t = 0 := by
  intro t₀ ht₀
  by_contra hne
  have hpos : 0 < f t₀ := lt_of_le_of_ne (h0 t₀ ht₀) (Ne.symm hne)
  obtain ⟨ε, hε, hball⟩ := Metric.eventually_nhds_iff.1
    (hf.continuousAt.eventually (lt_mem_nhds hpos))
  set a' := max 0 (t₀ - ε / 2)
  set b' := min L (t₀ + ε / 2)
  have hab : a' < b' := by
    simp only [a', b', max_lt_iff, lt_min_iff]
    refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> linarith [ht₀.1, ht₀.2]
  have hsub : 0 < ∫ t in a'..b', f t := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on
      (hf.intervalIntegrable _ _) (fun y hy => hball ?_) hab
    have h1 : t₀ - ε / 2 ≤ a' := le_max_right _ _
    have h2 : b' ≤ t₀ + ε / 2 := min_le_right _ _
    rw [Real.dist_eq, abs_lt]
    constructor <;> linarith [hy.1, hy.2]
  have hle : ∫ t in a'..b', f t ≤ ∫ t in (0 : ℝ)..L, f t := by
    refine intervalIntegral.integral_mono_interval (le_max_left _ _) hab.le (min_le_left _ _) ?_
      (hf.intervalIntegrable _ _)
    exact (MeasureTheory.ae_restrict_of_forall_mem measurableSet_Ioc
      (fun y hy => h0 y ⟨hy.1.le, hy.2⟩))
  linarith

theorem turn_one {z : ℝ → ℂ} {L : ℝ} (h : Closed z L) (ht : totalC z L = 2 * π) :
    ∃ (θ : ℝ → ℝ) (σ : ℝ), (σ = 1 ∨ σ = -1) ∧ (∀ t, HasDerivAt θ (angSpeed (utan z) t) t) ∧
      (∀ t, utan z t = exp (θ t * I)) ∧ (∀ t, θ (t + L) = θ t + 2 * π * σ) ∧
      ∀ t, 0 ≤ σ * angSpeed (utan z) t := by
  obtain ⟨a⟩ := h.angleData
  have hL := h.pos
  set ϖ := angSpeed (utan z) with hϖ
  have hϖc : Continuous ϖ := h.continuous_angSpeed
  have hθc := a.continuous
  have H1 : ∫ t in (0 : ℝ)..L, |ϖ t| = 2 * π := by rw [← h.totalC_eq]; exact ht
  have H2 : ∫ t in (0 : ℝ)..L, ϖ t = 2 * π * a.k := a.integral h
  have hii : ∀ u v : ℝ, IntervalIntegrable (fun t => |ϖ t|) MeasureTheory.volume u v :=
    fun u v => (hϖc.abs).intervalIntegrable u v
  -- variation bound
  have hV : ∀ u v, u ≤ v → |a.θ v - a.θ u| ≤ ∫ t in u..v, |ϖ t| := by
    intro u v huv
    rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => a.hasDeriv t)
      (hϖc.intervalIntegrable u v)]
    exact intervalIntegral.abs_integral_le_integral_abs huv
  have hsplit : ∀ x y, ∫ t in (0 : ℝ)..L, |ϖ t| =
      (∫ t in (0 : ℝ)..x, |ϖ t|) + (∫ t in x..y, |ϖ t|) + ∫ t in y..L, |ϖ t| := by
    intro x y
    rw [intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _),
      intervalIntegral.integral_add_adjacent_intervals (hii _ _) (hii _ _)]
  -- |k| ≤ 1
  have hk1 : |(a.k : ℝ)| ≤ 1 := by
    have := intervalIntegral.abs_integral_le_integral_abs (f := ϖ) (μ := MeasureTheory.volume)
      hL.le
    rw [H1, H2, abs_mul, abs_of_pos (by positivity : (0 : ℝ) < 2 * π)] at this
    have hp : (0 : ℝ) < 2 * π := by positivity
    nlinarith
  -- k ≠ 0
  have hk0 : a.k ≠ 0 := by
    intro hk
    have hθL : a.θ L = a.θ 0 := by have := a.turn 0; simp [hk] at this; exact this
    obtain ⟨xa, hxa, hmax⟩ := isCompact_Icc.exists_isMaxOn
      (Set.nonempty_Icc.2 hL.le) hθc.continuousOn
    obtain ⟨xb, hxb, hmin⟩ := isCompact_Icc.exists_isMinOn
      (Set.nonempty_Icc.2 hL.le) hθc.continuousOn
    have hrange : a.θ xa - a.θ xb ≤ π := by
      rcases le_total xa xb with hab | hab
      · have h1 := hV 0 xa hxa.1
        have h2 := hV xa xb hab
        have h3 := hV xb L hxb.2
        have := hsplit xa xb
        rw [abs_le] at h1 h2 h3
        linarith [h1.2, h2.1, h3.2]
      · have h1 := hV 0 xb hxb.1
        have h2 := hV xb xa hab
        have h3 := hV xa L hxa.2
        have := hsplit xb xa
        rw [abs_le] at h1 h2 h3
        linarith [h1.1, h2.2, h3.1]
    set c := (a.θ xa + a.θ xb) / 2 with hc
    have hbd : ∀ t ∈ Set.Icc 0 L, |a.θ t - c| ≤ π / 2 := by
      intro t ht
      have h1 : a.θ t ≤ a.θ xa := hmax ht
      have h2 : a.θ xb ≤ a.θ t := hmin ht
      rw [abs_le]; constructor <;> linarith
    have hcos : ∀ t ∈ Set.Icc 0 L, 0 ≤ Real.cos (a.θ t - c) := by
      intro t ht
      have := hbd t ht
      rw [abs_le] at this
      exact Real.cos_nonneg_of_neg_pi_div_two_le_of_le this.1 this.2
    -- the weighted integral of cos(θ - c) vanishes
    have hpt : ∀ t, ‖deriv z t‖ * Real.cos (a.θ t - c) =
        (exp (-(c * I)) * ((‖deriv z t‖ : ℂ) * utan z t)).re := by
      intro t
      rw [a.eq t, show exp (-(↑c * I)) * (↑‖deriv z t‖ * exp (↑(a.θ t) * I)) =
          (‖deriv z t‖ : ℂ) * exp (((a.θ t - c : ℝ) : ℂ) * I) by
        rw [mul_left_comm, ← Complex.exp_add]; push_cast; ring_nf]
      rw [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re]
    have hcontU : Continuous (fun t => (‖deriv z t‖ : ℂ) * utan z t) :=
      (Complex.continuous_ofReal.comp (continuous_norm.comp h.deriv_smooth.continuous)).mul
        h.utan_smooth.continuous
    have hint0 : ∫ t in (0 : ℝ)..L, ‖deriv z t‖ * Real.cos (a.θ t - c) = 0 := by
      simp only [hpt]
      have hc2 : Continuous (fun t => exp (-(↑c * I)) * ((‖deriv z t‖ : ℂ) * utan z t)) :=
        continuous_const.mul hcontU
      have e1 := ContinuousLinearMap.intervalIntegral_comp_comm Complex.reCLM
        (Continuous.intervalIntegrable (μ := MeasureTheory.volume) hc2 0 L)
      simp only [Complex.reCLM_apply] at e1
      rw [e1, intervalIntegral.integral_const_mul, h.integral_speed_utan]; simp
    have hzero := eq_zero_of_integral_eq_zero hL
      ((continuous_norm.comp h.deriv_smooth.continuous).mul
        (Real.continuous_cos.comp (hθc.sub continuous_const)))
      (fun t ht => mul_nonneg (norm_nonneg _) (hcos t ht)) hint0
    have hcz : ∀ t ∈ Set.Icc 0 L, Real.cos (a.θ t - c) = 0 := by
      intro t ht
      have := hzero t ht
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 (h.norm_pos t).ne'
      · exact h1
    -- so θ is constant on [0, L]
    have hpm : ∀ t ∈ Set.Icc 0 L, a.θ t - c = π / 2 ∨ a.θ t - c = -(π / 2) := by
      intro t ht
      have hb := hbd t ht
      rw [abs_le] at hb
      by_contra hne
      push_neg at hne
      have : 0 < Real.cos (a.θ t - c) :=
        Real.cos_pos_of_mem_Ioo ⟨lt_of_le_of_ne hb.1 (Ne.symm hne.2),
          lt_of_le_of_ne hb.2 hne.1⟩
      linarith [hcz t ht]
    have hconst : ∀ t ∈ Set.Icc 0 L, a.θ t = a.θ 0 := by
      intro t ht
      by_contra hne
      have h0 : (0 : ℝ) ∈ Set.Icc 0 L := ⟨le_rfl, hL.le⟩
      have hivt := intermediate_value_uIcc (a := 0) (b := t)
        (f := fun s => a.θ s - c) ((hθc.sub continuous_const).continuousOn)
      have hmem : (0 : ℝ) ∈ Set.uIcc (a.θ 0 - c) (a.θ t - c) := by
        rcases hpm 0 h0 with h1 | h1 <;> rcases hpm t ht with h2 | h2
        · exact absurd (by linarith) hne
        · rw [h1, h2]; exact Set.mem_uIcc.2 (Or.inr ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
        · rw [h1, h2]; exact Set.mem_uIcc.2 (Or.inl ⟨by linarith [pi_pos], by linarith [pi_pos]⟩)
        · exact absurd (by linarith) hne
      obtain ⟨s, hs, hs0⟩ := hivt hmem
      have hsI : s ∈ Set.Icc 0 L := by
        rw [Set.uIcc_of_le ht.1] at hs; exact ⟨hs.1, hs.2.trans ht.2⟩
      have := hcz s hsI
      simp only at hs0
      rw [hs0, Real.cos_zero] at this
      exact one_ne_zero this
    -- θ' = 0 on [0, L]
    have hϖ0 : ∀ t ∈ Set.Icc 0 L, ϖ t = 0 := by
      have hIoo : Set.Ioo 0 L ⊆ {t | ϖ t = 0} := by
        intro t ht
        have hev : a.θ =ᶠ[nhds t] fun _ => a.θ 0 :=
          Filter.eventually_of_mem (Ioo_mem_nhds ht.1 ht.2)
            (fun s hs => hconst s ⟨hs.1.le, hs.2.le⟩)
        have h1 := (hasDerivAt_const t (a.θ 0)).congr_of_eventuallyEq hev
        exact (a.hasDeriv t).unique h1
      have hcl := closure_minimal hIoo (isClosed_eq hϖc continuous_const)
      rw [closure_Ioo hL.ne] at hcl
      exact hcl
    have : ∫ t in (0 : ℝ)..L, |ϖ t| = 0 := by
      rw [intervalIntegral.integral_congr (g := fun _ => (0 : ℝ))]
      · simp
      · intro t ht
        rw [Set.uIcc_of_le hL.le] at ht
        simp [hϖ0 t ht]
    rw [H1] at this
    linarith [pi_pos]
  -- k = ±1
  have hk : a.k = 1 ∨ a.k = -1 := by
    rw [abs_le] at hk1
    have h1 : a.k ≤ 1 := by exact_mod_cast hk1.2
    have h2 : -1 ≤ a.k := by exact_mod_cast hk1.1
    omega
  set σ : ℝ := (a.k : ℝ) with hσ
  have hσ' : σ = 1 ∨ σ = -1 := by
    rcases hk with h1 | h1 <;> [left; right] <;> simp [hσ, h1]
  have hσsq : σ * σ = 1 := by rcases hσ' with h1 | h1 <;> rw [h1] <;> norm_num
  -- σ ϖ = |ϖ| on [0, L]
  have hg0 : ∀ t ∈ Set.Icc 0 L, 0 ≤ |ϖ t| - σ * ϖ t := by
    intro t _
    rcases hσ' with h1 | h1 <;> rw [h1]
    · linarith [le_abs_self (ϖ t)]
    · linarith [neg_abs_le (ϖ t)]
  have hgint : ∫ t in (0 : ℝ)..L, (|ϖ t| - σ * ϖ t) = 0 := by
    rw [intervalIntegral.integral_sub (hii 0 L) ((hϖc.intervalIntegrable 0 L).const_mul σ),
      intervalIntegral.integral_const_mul, H1, H2]
    rw [show σ * (2 * π * σ) = 2 * π * (σ * σ) by ring, hσsq]; ring
  have hgz := eq_zero_of_integral_eq_zero hL ((hϖc.abs).sub (continuous_const.mul hϖc)) hg0 hgint
  have hϖper : Function.Periodic ϖ L := by
    intro t
    have hh := deriv_comp_add_const (f := utan z) (a := L) (x := t)
    rw [show (fun x => utan z (x + L)) = utan z from funext h.utan_periodic] at hh
    simp only [hϖ, angSpeed, h.utan_periodic t, ← hh]
  refine ⟨a.θ, σ, hσ', a.hasDeriv, a.eq, a.turn, fun t => ?_⟩
  obtain ⟨s, hs, hst⟩ := hϖper.exists_mem_Ico₀ hL t
  rw [hst]
  have := hgz s ⟨hs.1, hs.2.le⟩
  simp only [Pi.sub_apply, Pi.mul_apply, ← hσ] at this
  linarith [abs_nonneg (ϖ s)]

end TuriMath.FenchelTheorem.Plane
