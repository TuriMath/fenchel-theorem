import Theorems.FenchelTheorem.PlaneBasic

/-!
# Fenchel's theorem, equality case: a convex plane curve has total curvature `2π` (Euler)

Plan: every curve point is on the boundary of the convex region `C`, so it has a supporting
line; the curve has a maximum of the support functional there, which forces the support line to
be the tangent line and gives a sign on `Im (conj z' z'')`. With `c₀` inside `C`, the quantity
`g t = Im (conj z' (c₀ - z))` never vanishes, so it has a constant sign, and so does the
tangent angular speed: the total curvature is `2π |k|` (`k` the tangent turning number).
The polar angle `φ` of `z - c₀` is strictly monotone; injectivity and convexity force it to
turn exactly once, and `sin (θ - φ) ≠ 0` forces `θ` and `φ` to turn the same number of times.
-/

open scoped ContDiff
open Real Complex

namespace TuriMath.FenchelTheorem.Plane

/-- Angular speed of the normalisation of a nonvanishing smooth curve. -/
lemma angSpeed_normalize {V : ℝ → ℂ} (hV : ContDiff ℝ ∞ V) (h0 : ∀ t, V t ≠ 0) (t : ℝ) :
    angSpeed (fun s => (‖V s‖⁻¹ : ℝ) • V s) t =
      ((starRingEnd ℂ) (V t) * deriv V t).im / ‖V t‖ ^ 2 := by
  have hn : ContDiff ℝ ∞ (fun s => ‖V s‖⁻¹) :=
    (hV.norm ℝ h0).inv (fun s => (norm_pos_iff.2 (h0 s)).ne')
  have h1 : HasDerivAt (fun s => ‖V s‖⁻¹) (deriv (fun s => ‖V s‖⁻¹) t) t :=
    ((hn.differentiable (by simp)) t).hasDerivAt
  have h2 : HasDerivAt V (deriv V t) t := ((hV.differentiable (by simp)) t).hasDerivAt
  have h3 : HasDerivAt (fun s => (‖V s‖⁻¹ : ℝ) • V s) (‖V t‖⁻¹ • deriv V t +
      deriv (fun s => ‖V s‖⁻¹) t • V t) t := h1.smul h2
  unfold angSpeed
  rw [h3.deriv]
  set n := ‖V t‖
  set c := deriv (fun s => ‖V s‖⁻¹) t
  have hnz : n ≠ 0 := (norm_pos_iff.2 (h0 t)).ne'
  have hsq : ((starRingEnd ℂ) (V t) * V t).im = 0 := by
    rw [mul_comm, Complex.mul_conj]; simp
  simp only [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_add]
  have e1 : (↑n⁻¹ * (starRingEnd ℂ) (V t) * (↑n⁻¹ * deriv V t)) =
      ((n⁻¹ * n⁻¹ : ℝ) : ℂ) * ((starRingEnd ℂ) (V t) * deriv V t) := by
    push_cast; ring
  have e2 : (↑n⁻¹ * (starRingEnd ℂ) (V t) * (↑c * V t)) =
      ((n⁻¹ * c : ℝ) : ℂ) * ((starRingEnd ℂ) (V t) * V t) := by
    push_cast; ring
  rw [e1, e2, Complex.add_im, Complex.im_ofReal_mul, Complex.im_ofReal_mul, hsq]
  field_simp
  ring

/-- A real-linear functional on `ℂ` in the frame `v, I v`. -/
lemma clm_frame (f : ℂ →L[ℝ] ℝ) (v w : ℂ) :
    ‖v‖ ^ 2 * f w = ((starRingEnd ℂ) v * w).re * f v + ((starRingEnd ℂ) v * w).im * f (I * v) := by
  have e : ((‖v‖ ^ 2 : ℝ) : ℂ) * w =
      (((starRingEnd ℂ) v * w).re : ℂ) * v + (((starRingEnd ℂ) v * w).im : ℂ) * (I * v) := by
    have : ((‖v‖ ^ 2 : ℝ) : ℂ) = v * (starRingEnd ℂ) v := by
      rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]
    rw [this]
    apply Complex.ext <;> simp [Complex.mul_re, Complex.mul_im] <;> try ring
  have := congrArg f e
  simp only [← Complex.real_smul, map_add, map_smul, smul_eq_mul] at this
  exact this

/-- At a global maximum the derivative vanishes and the second derivative is `≤ 0`. -/
lemma max_deriv {G G1 : ℝ → ℝ} {t c : ℝ} (hG : ∀ s, HasDerivAt G (G1 s) s)
    (hG1 : HasDerivAt G1 c t) (hmax : ∀ s, G s ≤ G t) : G1 t = 0 ∧ c ≤ 0 := by
  have hz : G1 t = 0 := (IsLocalMax.hasDerivAt_eq_zero (Filter.Eventually.of_forall hmax) (hG t))
  refine ⟨hz, ?_⟩
  by_contra hc
  push Not at hc
  have hsl := hasDerivAt_iff_tendsto_slope.mp hG1
  have hev : ∀ᶠ x in nhdsWithin t {t}ᶜ, 0 < slope G1 t x := hsl.eventually (eventually_gt_nhds hc)
  have hev' : ∀ᶠ x in nhdsWithin t (Set.Ioi t), 0 < G1 x := by
    have := (nhdsWithin_mono t (show Set.Ioi t ⊆ {t}ᶜ from fun x (hx : t < x) => (ne_of_gt hx : x ≠ t))) hev
    filter_upwards [this, self_mem_nhdsWithin] with x hx hxt
    rw [slope_def_field, hz, sub_zero] at hx
    exact (div_pos_iff_of_pos_right (sub_pos.2 hxt)).1 hx
  obtain ⟨b, hb, hbs⟩ := (mem_nhdsGT_iff_exists_Ioo_subset).1 hev'
  have hb' : t < b := hb
  obtain ⟨ξ, hξ, hξe⟩ := exists_hasDerivAt_eq_slope G G1 hb'
    (continuousOn_of_forall_continuousAt fun x _ => (hG x).continuousAt) (fun x _ => hG x)
  have hpos : 0 < G1 ξ := hbs hξ
  rw [hξe] at hpos
  have := (div_pos_iff_of_pos_right (sub_pos.2 hb')).1 hpos
  linarith [hmax b]

/-- A continuous nowhere-zero real function has constant sign. -/
lemma const_sign {g : ℝ → ℝ} (hg : Continuous g) (h0 : ∀ t, g t ≠ 0) :
    (∀ t, 0 < g t) ∨ (∀ t, g t < 0) := by
  have key : ∀ t, 0 < g 0 → 0 < g t := by
    intro t h
    by_contra hn; push Not at hn
    obtain ⟨s, _, hs⟩ := intermediate_value_uIcc (a := 0) (b := t) hg.continuousOn
      (show (0 : ℝ) ∈ Set.uIcc (g 0) (g t) from Set.mem_uIcc.2 (Or.inr ⟨hn, h.le⟩))
    exact h0 s hs
  have key' : ∀ t, g 0 < 0 → g t < 0 := by
    intro t h
    by_contra hn; push Not at hn
    obtain ⟨s, _, hs⟩ := intermediate_value_uIcc (a := 0) (b := t) hg.continuousOn
      (show (0 : ℝ) ∈ Set.uIcc (g 0) (g t) from Set.mem_uIcc.2 (Or.inl ⟨h.le, hn⟩))
    exact h0 s hs
  rcases (h0 0).lt_or_gt with h | h
  · exact Or.inr fun t => key' t h
  · exact Or.inl fun t => key t h

/-- A ray from an interior point meets the frontier at most once. -/
lemma ray_frontier {C : Set ℂ} (hC : Convex ℝ C) {c₀ x y : ℂ} (hc₀ : c₀ ∈ interior C)
    (hx : x ∈ frontier C) (hy : y ∈ frontier C) {μ : ℝ} (hμ0 : 0 < μ) (hμ1 : μ < 1)
    (hxy : x - c₀ = (μ : ℂ) * (y - c₀)) : False := by
  have hmem : x ∈ openSegment ℝ c₀ y := by
    refine ⟨1 - μ, μ, by linarith, hμ0, by ring, ?_⟩
    have : x = c₀ + (μ : ℂ) * (y - c₀) := by rw [← hxy]; ring
    rw [this, Complex.real_smul, Complex.real_smul]; push_cast; ring
  have := hC.openSegment_interior_closure_subset_interior hc₀ hy.1 hmem
  exact hx.2 this


/-- Support step: at each point of a convex curve, with `c₀` inside, `g t ≠ 0` and
`g t * Im (conj z' z'') ≥ 0`, where `g t = Im (conj z' (c₀ - z))`. -/
lemma support_step {z : ℝ → ℂ} {L : ℝ} (h : Closed z L) {C : Set ℂ} (hC : Convex ℝ C)
    {c₀ : ℂ} (hc₀ : c₀ ∈ interior C) (hfr : frontier C = Set.range z) (t : ℝ) :
    ((starRingEnd ℂ) (deriv z t) * (c₀ - z t)).im ≠ 0 ∧
      0 ≤ ((starRingEnd ℂ) (deriv z t) * (c₀ - z t)).im *
        ((starRingEnd ℂ) (deriv z t) * deriv (deriv z) t).im := by
  have hzfr : ∀ s, z s ∈ frontier C := fun s => hfr ▸ ⟨s, rfl⟩
  have hint : (interior C).Nonempty := ⟨c₀, hc₀⟩
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hC.interior isOpen_interior (hzfr t).2
  have hcl : closure C ⊆ {a | f a ≤ f (z t)} := by
    rw [← hC.closure_interior_eq_closure_of_nonempty_interior hint]
    exact closure_minimal (fun a ha => (hf a ha).le)
      (isClosed_le f.continuous continuous_const)
  have hmax : ∀ s, f (z s) ≤ f (z t) := fun s => hcl (hzfr s).1
  have hlt : f c₀ < f (z t) := hf c₀ hc₀
  have hzd : ∀ s, HasDerivAt z (deriv z s) s :=
    fun s => ((h.smooth.differentiable (by simp)) s).hasDerivAt
  have hz2 : HasDerivAt (deriv z) (deriv (deriv z) t) t :=
    ((h.deriv_smooth.differentiable (by simp)) t).hasDerivAt
  have hG : ∀ s, HasDerivAt (fun s => f (z s)) (f (deriv z s)) s :=
    fun s => f.hasFDerivAt.comp_hasDerivAt s (hzd s)
  have hG1 : HasDerivAt (fun s => f (deriv z s)) (f (deriv (deriv z) t)) t :=
    f.hasFDerivAt.comp_hasDerivAt t hz2
  obtain ⟨h1, h2⟩ := max_deriv hG hG1 hmax
  set v := deriv z t
  set ρ := f (I * v)
  have e1 := clm_frame f v (c₀ - z t)
  have e2 := clm_frame f v (deriv (deriv z) t)
  rw [h1, mul_zero, zero_add] at e1 e2
  have hn : 0 < ‖v‖ ^ 2 := by have := h.norm_pos t; positivity
  have hfc : f (c₀ - z t) < 0 := by rw [map_sub]; linarith
  set g := ((starRingEnd ℂ) v * (c₀ - z t)).im
  set K := ((starRingEnd ℂ) v * deriv (deriv z) t).im
  have hgρ : g * ρ < 0 := by rw [← e1]; exact mul_neg_of_pos_of_neg hn hfc
  have hKρ : K * ρ ≤ 0 := by rw [← e2]; exact mul_nonpos_of_nonneg_of_nonpos hn.le h2
  refine ⟨fun hg => by rw [hg, zero_mul] at hgρ; exact lt_irrefl _ hgρ, ?_⟩
  have hρ : ρ ≠ 0 := fun hρ => by rw [hρ, mul_zero] at hgρ; exact lt_irrefl _ hgρ
  have hp : 0 ≤ (g * ρ) * (K * ρ) := mul_nonneg_of_nonpos_of_nonpos hgρ.le hKρ
  have hρ2 : 0 < ρ ^ 2 := by positivity
  have : 0 ≤ (g * K) * ρ ^ 2 := by nlinarith
  exact nonneg_of_mul_nonneg_left this hρ2

theorem convex_total {z : ℝ → ℂ} {L : ℝ} (h : Closed z L) (hc : IsConvexC z L) :
    totalC z L = 2 * π := by
  obtain ⟨hinj, C, hC, ⟨c₀, hc₀⟩, hfr⟩ := hc
  have hzfr : ∀ s, z s ∈ frontier C := fun s => hfr ▸ ⟨s, rfl⟩
  set g : ℝ → ℝ := fun t => ((starRingEnd ℂ) (deriv z t) * (c₀ - z t)).im with hg
  have hgc : Continuous g := Complex.continuous_im.comp
    ((Complex.continuous_conj.comp h.deriv_smooth.continuous).mul
      (continuous_const.sub h.smooth.continuous))
  have hstep := support_step h hC hc₀ hfr
  -- constant sign σ
  obtain ⟨σ, hσ, hσg⟩ : ∃ σ : ℝ, (σ = 1 ∨ σ = -1) ∧ ∀ t, 0 < σ * g t := by
    rcases const_sign hgc (fun t => (hstep t).1) with hp | hn
    · exact ⟨1, Or.inl rfl, fun t => by simpa using hp t⟩
    · exact ⟨-1, Or.inr rfl, fun t => by simpa using hn t⟩
  -- the tangent angle turns monotonically
  have hθs : ∀ t, 0 ≤ σ * angSpeed (utan z) t := by
    intro t
    rw [h.angSpeed_eq]
    have h1 := (hstep t).2
    have h2 := hσg t
    have hn : 0 < ‖deriv z t‖ ^ 2 := by have := h.norm_pos t; positivity
    simp only [hg] at h2
    rw [mul_div_assoc']
    apply div_nonneg _ hn.le
    rcases hσ with rfl | rfl <;> nlinarith
  obtain ⟨a⟩ := h.angleData
  have htot : totalC z L = σ * (2 * π * a.k) := by
    rw [h.totalC_eq, ← a.integral h, ← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    have := hθs t
    rcases hσ with rfl | rfl
    · simp only [one_mul] at this ⊢; exact abs_of_nonneg this
    · simp only [neg_one_mul] at this ⊢; exact abs_of_nonpos (by linarith)
  -- polar angle of `z - c₀`
  set W : ℝ → ℂ := fun t => z t - c₀ with hWdef
  have hW0 : ∀ t, W t ≠ 0 := by
    intro t hW
    have : z t = c₀ := sub_eq_zero.1 hW
    exact (hzfr t).2 (this ▸ hc₀)
  have hWs : ContDiff ℝ ∞ W := h.smooth.sub contDiff_const
  have hWn : ∀ t, 0 < ‖W t‖ := fun t => norm_pos_iff.2 (hW0 t)
  set U : ℝ → ℂ := fun t => (‖W t‖⁻¹ : ℝ) • W t with hUdef
  have hUs : ContDiff ℝ ∞ U :=
    ((hWs.norm ℝ hW0).inv (fun t => (hWn t).ne')).smul hWs
  have hUn : ∀ t, ‖U t‖ = 1 := by
    intro t; simp [hUdef, norm_smul, (hWn t).ne']
  have hUper : Function.Periodic U L := by
    intro t; simp [hUdef, hWdef, h.periodic t]
  obtain ⟨φ, hφd, hφ⟩ := exists_lift (hUs.of_le (by simp)) hUn
  obtain ⟨m, hm⟩ := lift_periodic (hUs.of_le (by simp)) hUper hφd hφ
  have hdW : ∀ t, deriv W t = deriv z t := fun t => by
    simp [hWdef, deriv_sub_const]
  have hφs : ∀ t, 0 < σ * angSpeed U t := by
    intro t
    rw [angSpeed_normalize hWs hW0 t, hdW]
    have e : ((starRingEnd ℂ) (W t) * deriv z t).im = g t := by
      simp only [hg, hWdef, Complex.mul_im, Complex.conj_re, Complex.conj_im, Complex.sub_re,
        Complex.sub_im]
      ring
    rw [e, mul_div_assoc']
    exact div_pos (hσg t) (by have := hWn t; positivity)
  have hφc : Continuous φ := continuous_iff_continuousAt.2 fun t => (hφd t).continuousAt
  have hσm : 0 < σ * m := by
    have hint : φ L - φ 0 = ∫ t in (0 : ℝ)..L, angSpeed U t :=
      (intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hφd t)
        ((Plane.continuous_angSpeed (hUs.of_le (by simp))).intervalIntegrable 0 L)).symm
    have hpos : 0 < ∫ t in (0 : ℝ)..L, σ * angSpeed U t :=
      intervalIntegral.intervalIntegral_pos_of_pos_on
        (((Plane.continuous_angSpeed (hUs.of_le (by simp))).const_mul σ).intervalIntegrable 0 L)
        (fun t _ => hφs t) h.pos
    rw [intervalIntegral.integral_const_mul, ← hint] at hpos
    have h0 := hm 0
    simp only [zero_add] at h0
    rw [h0] at hpos
    have : 0 < (σ * m) * (2 * π) := by nlinarith [Real.pi_pos]
    exact pos_of_mul_pos_left this (by positivity)
  have hσm1 : σ * m < 2 := by
    by_contra hge
    push Not at hge
    have h0 := hm 0
    simp only [zero_add] at h0
    have hmem : φ 0 + 2 * π * σ ∈ Set.uIcc (φ 0) (φ L) := by
      rw [h0]
      rcases hσ with rfl | rfl
      · refine Set.mem_uIcc.2 (Or.inl ⟨by nlinarith [Real.pi_pos], ?_⟩)
        nlinarith [Real.pi_pos]
      · refine Set.mem_uIcc.2 (Or.inr ⟨?_, by nlinarith [Real.pi_pos]⟩)
        nlinarith [Real.pi_pos]
    obtain ⟨s, hs, hφs'⟩ := intermediate_value_uIcc (a := 0) (b := L) hφc.continuousOn hmem
    rw [Set.uIcc_of_le h.pos.le] at hs
    have hs0 : s ≠ 0 := by
      rintro rfl
      rcases hσ with rfl | rfl <;> linarith [Real.pi_pos]
    have hsL : s ≠ L := by
      rintro rfl
      rw [h0] at hφs'
      have : (m : ℝ) = σ := by nlinarith [Real.pi_pos]
      rw [this] at hge
      rcases hσ with rfl | rfl <;> norm_num at hge
    have hU : U s = U 0 := by
      rw [hφ s, hφ 0, hφs', Complex.exp_eq_exp_iff_exists_int]
      rcases hσ with rfl | rfl
      · exact ⟨1, by push_cast; ring⟩
      · exact ⟨-1, by push_cast; ring⟩
    -- `W s` is a positive multiple of `W 0`
    set μ := ‖W s‖ / ‖W 0‖ with hμ
    have hμ0 : 0 < μ := div_pos (hWn s) (hWn 0)
    have hWsμ : W s = (μ : ℂ) * W 0 := by
      have e := congrArg (fun x => (‖W s‖ : ℂ) * x) hU
      simp only [hUdef, Complex.real_smul] at e
      rw [← mul_assoc, ← Complex.ofReal_mul, mul_inv_cancel₀ (hWn s).ne', Complex.ofReal_one,
        one_mul] at e
      rw [e, hμ]; push_cast; ring
    rcases lt_trichotomy μ 1 with hlt | heq | hgt
    · exact ray_frontier hC hc₀ (hzfr s) (hzfr 0) hμ0 hlt hWsμ
    · rw [heq, Complex.ofReal_one, one_mul] at hWsμ
      have : z s = z 0 := by simpa [hWdef] using hWsμ
      exact hs0 (hinj ⟨hs.1, lt_of_le_of_ne hs.2 hsL⟩ ⟨le_rfl, h.pos⟩ this)
    · refine ray_frontier hC hc₀ (hzfr 0) (hzfr s) (inv_pos.2 hμ0) (inv_lt_one_of_one_lt₀ hgt) ?_
      show W 0 = (μ⁻¹ : ℝ) * W s
      rw [hWsμ, ← mul_assoc, ← Complex.ofReal_mul, inv_mul_cancel₀ hμ0.ne', Complex.ofReal_one,
        one_mul]
  have hσm' : σ * m = 1 := by
    rcases hσ with rfl | rfl
    · have h1 : (0 : ℤ) < m := by exact_mod_cast (by linarith : (0 : ℝ) < m)
      have h2 : m < (2 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 2)
      have : m = 1 := by omega
      simp [this]
    · have h1 : m < (0 : ℤ) := by exact_mod_cast (by linarith : (m : ℝ) < 0)
      have h2 : (-2 : ℤ) < m := by exact_mod_cast (by linarith : (-2 : ℝ) < m)
      have : m = -1 := by omega
      simp [this]
  -- the tangent angle and the polar angle turn equally often
  set D : ℝ → ℝ := fun t => a.θ t - φ t with hD
  have hDc : Continuous D := a.continuous.sub hφc
  have hsin : ∀ t, 0 < σ * Real.sin (D t) := by
    intro t
    have e1 : Real.sin (D t) = (utan z t * (starRingEnd ℂ) (U t)).im := by
      rw [← Complex.exp_ofReal_mul_I_im, a.eq t, hφ t, ← Complex.exp_conj, ← Complex.exp_add]
      congr 2
      simp only [hD, map_mul, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have e2 : (utan z t * (starRingEnd ℂ) (U t)).im = (‖deriv z t‖⁻¹ * ‖W t‖⁻¹) * g t := by
      simp only [utan, hUdef, hg, hWdef, Complex.real_smul, map_mul, Complex.conj_ofReal,
        Complex.mul_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, Complex.conj_re,
        Complex.conj_im, Complex.sub_re, Complex.sub_im]
      ring
    rw [e1, e2, mul_left_comm]
    exact mul_pos (by have := h.norm_pos t; have := hWn t; positivity) (hσg t)
  have hkm : a.k = m := by
    have hDL : D L = D 0 + 2 * π * (a.k - m) := by
      have h1 := a.turn 0
      have h2 := hm 0
      simp only [zero_add] at h1 h2
      simp only [hD, h1, h2]; ring
    have hzero : ∀ N : ℤ, (N : ℝ) * π ∈ Set.uIcc (D 0) (D L) → False := by
      intro N hN
      obtain ⟨s, _, hs⟩ := intermediate_value_uIcc (a := 0) (b := L) hDc.continuousOn hN
      have := hsin s
      rw [hs, Real.sin_int_mul_pi, mul_zero] at this
      exact lt_irrefl _ this
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have hle : (a.k : ℝ) - m ≤ -1 := by
        have : a.k - m ≤ (-1 : ℤ) := by omega
        exact_mod_cast this
      refine hzero ⌊D 0 / π⌋ (Set.mem_uIcc.2 (Or.inr ⟨?_, ?_⟩))
      · have h1 := Int.sub_one_lt_floor (D 0 / π)
        have h2 : (D 0 / π - 1) * π < (⌊D 0 / π⌋ : ℝ) * π :=
          mul_lt_mul_of_pos_right h1 Real.pi_pos
        rw [sub_mul, div_mul_cancel₀ _ Real.pi_ne_zero] at h2
        rw [hDL]; nlinarith [Real.pi_pos]
      · have h1 := Int.floor_le (D 0 / π)
        have h2 := mul_le_mul_of_nonneg_right h1 Real.pi_pos.le
        rwa [div_mul_cancel₀ _ Real.pi_ne_zero] at h2
    · have hle : 1 ≤ (a.k : ℝ) - m := by
        have : 1 ≤ a.k - m := by omega
        exact_mod_cast this
      refine hzero ⌈D 0 / π⌉ (Set.mem_uIcc.2 (Or.inl ⟨?_, ?_⟩))
      · have h1 := Int.le_ceil (D 0 / π)
        have h2 := mul_le_mul_of_nonneg_right h1 Real.pi_pos.le
        rwa [div_mul_cancel₀ _ Real.pi_ne_zero] at h2
      · have h1 := Int.ceil_lt_add_one (D 0 / π)
        have h2 : (⌈D 0 / π⌉ : ℝ) * π < (D 0 / π + 1) * π :=
          mul_lt_mul_of_pos_right h1 Real.pi_pos
        rw [add_mul, div_mul_cancel₀ _ Real.pi_ne_zero] at h2
        rw [hDL]; nlinarith [Real.pi_pos]
  rw [htot, hkm]
  linear_combination (2 * π) * hσm'

end TuriMath.FenchelTheorem.Plane
