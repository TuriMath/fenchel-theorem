import Theorems.FenchelTheorem.A
/-!
# Fenchel's theorem, part 1: total absolute curvature ≥ 2π (Euler)

Proof: the unit tangent `T = γ'/‖γ'‖` is a closed curve on the unit sphere with
`∫ ‖γ'‖ T = γ(L) - γ(0) = 0`. Arc length bounds angle (`angle_le_arclength`, via the fencing
theorem `image_le_of_liminf_slope_right_le_deriv_boundary` and the triangle inequality for angles).
If `T` had length `< 2π`, the two arcs between `T 0` and the point halfway along `T` would keep
`T` in the open hemisphere centred at `T 0 + T t₁`, contradicting `∫ ‖γ'‖ T = 0` (`sphere_lemma`).
-/
open scoped ContDiff
open Real InnerProductGeometry
namespace TuriMath.FenchelTheorem.Ineq

abbrev E3 := A.E3

lemma chord_eq (x y : E3) (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    ‖x - y‖ = 2 * Real.sin (angle x y / 2) := by
  have hc : Real.cos (angle x y) = inner ℝ x y := by
    have := cos_angle_mul_norm_mul_norm x y
    simpa [hx, hy] using this
  have h0 := angle_nonneg x y
  have h1 := angle_le_pi x y
  have hs : 0 ≤ Real.sin (angle x y / 2) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have hsq : ‖x - y‖^2 = (2 * Real.sin (angle x y / 2))^2 := by
    rw [@norm_sub_sq_real, hx, hy, ← hc]
    have : Real.cos (angle x y) = 1 - 2 * Real.sin (angle x y / 2)^2 := by
      have h2 := Real.sin_sq_add_cos_sq (angle x y / 2)
      have e := Real.cos_two_mul (angle x y / 2)
      rw [show 2 * (angle x y / 2) = angle x y by ring] at e
      rw [e]; linarith
    rw [this]; ring
  exact (sq_eq_sq₀ (norm_nonneg _) (by positivity)).1 hsq


lemma angle_eq_arccos {x y : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y = Real.arccos (inner ℝ x y) := by simp [angle, hx, hy]

lemma angle_self_unit {T : ℝ → E3} (hn : ∀ t, ‖T t‖ = 1) (t : ℝ) : angle (T t) (T t) = 0 :=
  angle_self (norm_ne_zero_iff.1 (by rw [hn]; norm_num))

lemma angle_le_arclength {T : ℝ → E3} (hT : ContDiff ℝ 1 T) (hn : ∀ t, ‖T t‖ = 1) {a b : ℝ}
    (hab : a ≤ b) : angle (T a) (T b) ≤ ∫ t in a..b, ‖deriv T t‖ := by
  have hdc : Continuous (fun t => ‖deriv T t‖) :=
    continuous_norm.comp (hT.continuous_deriv le_rfl)
  have hfc : Continuous (fun t => angle (T a) (T t)) := by
    have : (fun t => angle (T a) (T t)) = fun t => Real.arccos (inner ℝ (T a) (T t)) :=
      funext fun t => angle_eq_arccos (hn a) (hn t)
    rw [this]
    exact Real.continuous_arccos.comp (continuous_const.inner hT.continuous)
  refine image_le_of_liminf_slope_right_le_deriv_boundary (f := fun t => angle (T a) (T t))
    (B := fun t => ∫ s in a..t, ‖deriv T s‖) (B' := fun t => ‖deriv T t‖)
    hfc.continuousOn (by simp [angle_self_unit hn]) ?_ ?_ ?_ ⟨hab, le_rfl⟩
  · exact (intervalIntegral.continuous_primitive (fun _ _ => hdc.intervalIntegrable _ _) a).continuousOn
  · intro x _
    exact (hdc.integral_hasStrictDerivAt a x).hasDerivAt.hasDerivWithinAt
  · intro x hx r hr
    have hr0 : 0 < r := lt_of_le_of_lt (norm_nonneg _) hr
    have hTd : HasDerivAt T (deriv T x) x :=
      ((hT.differentiable (by norm_num)) x).hasDerivAt
    set κ := ‖deriv T x‖ with hκ
    set r' := (κ + r) / 2 with hr'
    have hκr' : κ < r' := by rw [hr']; linarith
    have hr'r : r' < r := by rw [hr']; linarith
    have hq0 : 0 < r' / r := by positivity
    have hq1 : r' / r < 1 := (div_lt_one hr0).2 hr'r
    set q := r' / r with hq
    have hchord := (hTd.hasDerivWithinAt (s := Set.Ioi x)).limsup_norm_slope_le hκr'
    set δ := min 1 (1 - q) with hδ
    have hδpos : 0 < δ := lt_min one_pos (by linarith)
    have hang : ∀ᶠ z in nhds x, angle (T x) (T z) < δ := by
      have hc : Continuous (fun z => angle (T x) (T z)) := by
        have : (fun t => angle (T x) (T t)) = fun t => Real.arccos (inner ℝ (T x) (T t)) :=
          funext fun t => angle_eq_arccos (hn x) (hn t)
        rw [this]
        exact Real.continuous_arccos.comp (continuous_const.inner hT.continuous)
      have h0 : angle (T x) (T x) = 0 := angle_self_unit hn x
      have := hc.continuousAt (x := x)
      exact this.eventually (gt_mem_nhds (by show angle (T x) (T x) < δ; rw [h0]; exact hδpos))
    have hall : ∀ᶠ z in nhdsWithin x (Set.Ioi x),
        ‖z - x‖⁻¹ * ‖T z - T x‖ < r' ∧ angle (T x) (T z) < δ ∧ x < z :=
      hchord.and ((hang.filter_mono nhdsWithin_le_nhds).and self_mem_nhdsWithin)
    refine (hall.mono ?_).frequently
    rintro z ⟨h1, h2, h3⟩
    have hzx : 0 < z - x := by linarith
    rw [slope_def_field]
    set θ := angle (T x) (T z) with hθ
    have htri : angle (T a) (T z) ≤ angle (T a) (T x) + θ :=
      angle_le_angle_add_angle _ _ _
    have hθr : θ < r * (z - x) := by
      rcases (angle_nonneg (T x) (T z)).eq_or_lt with h0 | hpos
      · rw [← hθ] at h0; rw [← h0]; positivity
      · have hc := chord_eq (T x) (T z) (hn x) (hn z)
        rw [← hθ] at hc
        have hs := Real.sin_gt_sub_cube (x := θ / 2) (by linarith)
        have hch : ‖T x - T z‖ < r' * (z - x) := by
          rw [Real.norm_eq_abs, abs_of_pos hzx, inv_mul_lt_iff₀ hzx] at h1
          rw [norm_sub_rev]; linarith
        have hr'q : r' = q * r := by rw [hq]; field_simp
        have hθ1 : θ ≤ 1 := by have := min_le_left 1 (1 - q); linarith
        have hθ2 : θ < 1 - q := by have := min_le_right 1 (1 - q); linarith
        have hθ3 : θ ^ 2 < 1 - q := by nlinarith
        have h5 : θ * q < q * (r * (z - x)) := by
          rw [hc] at hch
          nlinarith [hs, mul_pos hpos hq0]
        nlinarith [h5]
    rw [div_lt_iff₀ hzx]
    linarith

lemma inner_eq_cos {x y : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    inner ℝ x y = Real.cos (angle x y) := by
  have := cos_angle_mul_norm_mul_norm x y
  simpa [hx, hy] using this.symm

/-- If `z` is within angle `< π` (in total) of two unit vectors, it has positive inner product
with their sum. -/
lemma inner_add_pos {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h : angle x z + angle z y < π) : 0 < inner ℝ z (x + y) := by
  rw [inner_add_right, inner_eq_cos hz hx,
    inner_eq_cos hz hy, angle_comm z x]
  have h1 : angle x z < π - angle z y := by linarith
  have h2 : Real.cos (π - angle z y) < Real.cos (angle x z) :=
    Real.strictAntiOn_cos ⟨angle_nonneg _ _, angle_le_pi _ _⟩ ⟨by linarith [angle_le_pi z y], by linarith [angle_nonneg z y]⟩ h1 |> fun h => by
      simpa using h
  rw [Real.cos_pi_sub] at h2
  linarith

theorem sphere_lemma {T : ℝ → E3} {s : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hT : ContDiff ℝ 1 T)
    (hn : ∀ t, ‖T t‖ = 1) (hper : Function.Periodic T L) (hs : Continuous s)
    (hs0 : ∀ t, 0 < s t) (hint : ∫ t in (0 : ℝ)..L, s t • T t = 0) :
    2 * π ≤ ∫ t in (0 : ℝ)..L, ‖deriv T t‖ := by
  by_contra hlt
  push_neg at hlt
  have hdc : Continuous (fun t => ‖deriv T t‖) :=
    continuous_norm.comp (hT.continuous_deriv le_rfl)
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun t => ‖deriv T t‖) MeasureTheory.volume a b :=
    fun a b => hdc.intervalIntegrable a b
  set m : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, ‖deriv T u‖ with hm
  have hmc : Continuous m := intervalIntegral.continuous_primitive (fun _ _ => hii _ _) 0
  have hseg : ∀ a b, ∫ u in a..b, ‖deriv T u‖ = m b - m a := by
    intro a b
    simp only [hm]
    rw [← intervalIntegral.integral_interval_sub_left (hii 0 b) (hii 0 a)]
  have hm0 : m 0 = 0 := by simp [hm]
  have hmmono : ∀ a b, a ≤ b → m a ≤ m b := by
    intro a b hab
    have : 0 ≤ ∫ u in a..b, ‖deriv T u‖ :=
      intervalIntegral.integral_nonneg hab (fun _ _ => norm_nonneg _)
    rw [hseg] at this; linarith
  have hℓ : m L = ∫ t in (0 : ℝ)..L, ‖deriv T t‖ := by simp [hm]
  have hℓ0 : 0 ≤ m L := by rw [hm0.symm]; exact hmmono _ _ hL.le |> fun h => by linarith [hm0]
  -- halfway point
  obtain ⟨t₁, ht₁, hmt₁⟩ : ∃ t₁ ∈ Set.Icc (0 : ℝ) L, m t₁ = m L / 2 :=
    intermediate_value_Icc hL.le hmc.continuousOn ⟨by rw [hm0]; linarith, by linarith⟩
  set p := T 0
  set q := T t₁
  have hpL : T L = p := by simpa using hper 0
  have key : ∀ t ∈ Set.Icc (0 : ℝ) L, 0 < inner ℝ (T t) (p + q) := by
    intro t ht
    rcases le_total t t₁ with h | h
    · have a1 := angle_le_arclength hT hn ht.1 |> fun hh => hh
      have a2 := angle_le_arclength hT hn h
      have a1' : angle p (T t) ≤ m t - m 0 := by
        have := angle_le_arclength hT hn (a := 0) (b := t) ht.1
        rwa [hseg] at this
      have a2' : angle (T t) q ≤ m t₁ - m t := by rwa [hseg] at a2
      refine inner_add_pos (x := p) (y := q) (hn 0) (hn t₁) (hn t) ?_
      linarith
    · have a1 := angle_le_arclength hT hn (a := t₁) (b := t) h
      have a2 := angle_le_arclength hT hn (a := t) (b := L) ht.2
      rw [hseg] at a1 a2
      rw [hpL] at a2
      have := inner_add_pos (x := q) (y := p) (hn t₁) (hn 0) (hn t) (by linarith)
      rwa [add_comm] at this
  have hpos : 0 < ∫ t in (0 : ℝ)..L, inner ℝ (p + q) (s t • T t) := by
    refine intervalIntegral.intervalIntegral_pos_of_pos_on ?_ ?_ hL
    · exact Continuous.intervalIntegrable (μ := MeasureTheory.volume) (continuous_const.inner (hs.smul hT.continuous)) 0 L
    · intro t ht
      rw [real_inner_smul_right, real_inner_comm]
      exact mul_pos (hs0 t) (key t ⟨ht.1.le, ht.2.le⟩)
  have h0 : ∫ t in (0 : ℝ)..L, inner ℝ (p + q) (s t • T t) = 0 := by
    have := ContinuousLinearMap.intervalIntegral_comp_comm (innerSL ℝ (p + q))
      (Continuous.intervalIntegrable (μ := MeasureTheory.volume) (hs.smul hT.continuous) 0 L)
    simp only [innerSL_apply_apply] at this
    have h2 : (∫ t in (0 : ℝ)..L, (s • T) t) = 0 := hint
    rw [show (fun t => inner ℝ (p + q) (s t • T t)) = fun x => inner ℝ (p + q) ((s • T) x) from rfl, this, h2]
    simp
  linarith

/-- **The inequality half of Fenchel's theorem**: `2π ≤` total absolute curvature. -/
theorem total_curvature_ge {γ : ℝ → E3} {L : ℝ} (hL : 0 < L) (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ L) (hreg : ∀ t, deriv γ t ≠ 0) :
    2 * π ≤ A.totalCurvature γ L := by
  have hdγ : ContDiff ℝ ∞ (deriv γ) := by
    simpa using hγ.iterate_deriv 1
  have hnc : ContDiff ℝ ∞ (fun t => ‖deriv γ t‖) := hdγ.norm ℝ hreg
  have hnpos : ∀ t, 0 < ‖deriv γ t‖ := fun t => norm_pos_iff.2 (hreg t)
  have hTc : ContDiff ℝ ∞ (A.unitTangent γ) := by
    unfold A.unitTangent
    exact (hnc.inv (fun t => (hnpos t).ne')).smul hdγ
  have hn : ∀ t, ‖A.unitTangent γ t‖ = 1 := by
    intro t
    simp [A.unitTangent, norm_smul, (hnpos t).ne']
  have hTper : Function.Periodic (A.unitTangent γ) L := by
    intro t
    have : deriv γ (t + L) = deriv γ t := by
      have h := deriv_comp_add_const (f := γ) (a := L) (x := t)
      rw [show (fun x => γ (x + L)) = γ from funext hper] at h
      exact h.symm
    simp [A.unitTangent, this]
  have hint : ∫ t in (0 : ℝ)..L, ‖deriv γ t‖ • A.unitTangent γ t = 0 := by
    have : ∀ t, ‖deriv γ t‖ • A.unitTangent γ t = deriv γ t := by
      intro t
      simp [A.unitTangent, smul_smul, (hnpos t).ne']
    simp only [this]
    rw [intervalIntegral.integral_deriv_eq_sub (fun t _ => (hγ.differentiable (by simp)) t)
      ((hdγ.continuous).intervalIntegrable 0 L)]
    have := hper 0
    simp at this
    simp [this]
  have key := sphere_lemma hL (hTc.of_le (by simp)) hn hTper hnc.continuous hnpos hint
  have : A.totalCurvature γ L = ∫ t in (0 : ℝ)..L, ‖deriv (A.unitTangent γ) t‖ := by
    unfold A.totalCurvature A.curvature
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [div_mul_cancel₀ _ (hnpos t).ne']
  rw [this]; exact key

end TuriMath.FenchelTheorem.Ineq
