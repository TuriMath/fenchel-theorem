import Theorems.FenchelTheorem.TurnOne

/-!
# Fenchel's theorem, equality case: total curvature `2π` ⇒ convex (Euler, helper)

Given a smooth closed plane curve whose tangent angle `θ` turns monotonically (`σ θ' ≥ 0`)
by exactly `2πσ` over a period, we show it is simple and bounds the convex set
`C = {w | ∀ t, 0 ≤ σ Im (conj T(t) (w - z t))}` (intersection of the half-planes on the inner
side of every tangent line).
-/

open scoped ContDiff
open Real Complex

namespace TuriMath.FenchelTheorem.Plane

lemma exists_Icc_eq' {X : Type*} {f : ℝ → X} {L : ℝ} (hL : 0 < L) (hper : Function.Periodic f L)
    (a t : ℝ) : ∃ t' ∈ Set.Icc a (a + L), f t' = f t :=
  ⟨toIcoMod hL a t, Set.Ico_subset_Icc_self (toIcoMod_mem_Ico hL a t), by
    rw [← self_sub_toIcoDiv_zsmul]; exact hper.sub_zsmul_eq _⟩

/-- Signed position along the tangent line at `s`. -/
noncomputable def Rf (z : ℝ → ℂ) (s : ℝ) (w : ℂ) : ℝ := ((starRingEnd ℂ) (utan z s) * (w - z s)).re

/-- The data of a monotone tangent angle with turning `2πσ`. -/
structure MonoTurn (z : ℝ → ℂ) (L : ℝ) where
  θ : ℝ → ℝ
  σ : ℝ
  hσ : σ = 1 ∨ σ = -1
  hθd : ∀ t, HasDerivAt θ (angSpeed (utan z) t) t
  hθ : ∀ t, utan z t = exp (θ t * I)
  turn : ∀ t, θ (t + L) = θ t + 2 * π * σ
  mono : ∀ t, 0 ≤ σ * angSpeed (utan z) t

/-- First contact: a nonnegative `H` starting at `0`, decreasing while `R > 0` and not frozen
forever, reaches a time where `H = R = 0`. -/
lemma first_contact {H R p : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hH : ∀ s, HasDerivAt H (-(p s * R s)) s) (hR : Continuous R) (hp : ∀ s, 0 ≤ p s)
    (hpos : ∃ s ∈ Set.Ioo a b, 0 < p s) (hH0 : H a = 0) (hHnn : ∀ s ∈ Set.Icc a b, 0 ≤ H s)
    (hRa : 0 < R a) : ∃ s ∈ Set.Icc a b, H s = 0 ∧ R s = 0 := by
  have Hc : Continuous H := continuous_iff_continuousAt.2 fun s => (hH s).continuousAt
  have anti : ∀ c, a ≤ c → c ≤ b → (∀ s ∈ Set.Ioo a c, 0 < R s) → AntitoneOn H (Set.Icc a c) := by
    intro c _ _ hpos'
    apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) Hc.continuousOn
      (fun u _ => (hH u).differentiableAt.differentiableWithinAt)
    intro u hu
    rw [interior_Icc] at hu
    rw [(hH u).deriv, neg_nonpos]
    exact mul_nonneg (hp u) (hpos' u hu).le
  by_cases hS : ∃ s ∈ Set.Icc a b, R s ≤ 0
  · set S := {s | s ∈ Set.Icc a b ∧ R s ≤ 0} with hSdef
    have hSc : IsClosed S := isClosed_Icc.inter (isClosed_le hR continuous_const)
    have hSne : S.Nonempty := hS
    have hSb : BddBelow S := ⟨a, fun x hx => hx.1.1⟩
    set s₁ := sInf S
    have hs₁ : s₁ ∈ S := hSc.csInf_mem hSne hSb
    have hlt : ∀ s ∈ Set.Ico a s₁, 0 < R s := by
      intro s hs
      by_contra hc; push_neg at hc
      have : s₁ ≤ s := csInf_le hSb ⟨⟨hs.1, by linarith [hs.2, hs₁.1.2]⟩, hc⟩
      linarith [hs.2]
    have hR0 : R s₁ = 0 := by
      obtain ⟨r, hr, hRr⟩ : ∃ r ∈ Set.Icc a s₁, R r = 0 :=
        intermediate_value_Icc' hs₁.1.1 hR.continuousOn ⟨hs₁.2, hRa.le⟩
      have : s₁ ≤ r := csInf_le hSb ⟨⟨hr.1, hr.2.trans hs₁.1.2⟩, hRr.le⟩
      rw [← le_antisymm hr.2 this]; exact hRr
    have hA := anti s₁ hs₁.1.1 hs₁.1.2 (fun s hs => hlt s ⟨hs.1.le, hs.2⟩)
    have h1 := hA ⟨le_rfl, hs₁.1.1⟩ ⟨hs₁.1.1, le_rfl⟩ hs₁.1.1
    refine ⟨s₁, hs₁.1, le_antisymm (by linarith) (hHnn s₁ hs₁.1), hR0⟩
  · push_neg at hS
    exfalso
    have hA := anti b hab le_rfl (fun s hs => hS s ⟨hs.1.le, hs.2.le⟩)
    obtain ⟨s, hs, hps⟩ := hpos
    have hzero : ∀ u ∈ Set.Ioo a b, H u = 0 := by
      intro u hu
      have := hA ⟨le_rfl, hab⟩ ⟨hu.1.le, hu.2.le⟩ hu.1.le
      exact le_antisymm (by linarith) (hHnn u ⟨hu.1.le, hu.2.le⟩)
    have hev : H =ᶠ[nhds s] fun _ => (0 : ℝ) :=
      Filter.eventually_of_mem (isOpen_Ioo.mem_nhds hs) hzero
    have hd := (hH s).unique ((hasDerivAt_const s (0 : ℝ)).congr_of_eventuallyEq hev)
    have : p s * R s = 0 := by linarith
    rcases mul_eq_zero.1 this with h1 | h1
    · linarith
    · linarith [hS s ⟨hs.1.le, hs.2.le⟩]

namespace MonoTurn

variable {z : ℝ → ℂ} {L : ℝ} (M : MonoTurn z L)

lemma σsq : M.σ * M.σ = 1 := by rcases M.hσ with h | h <;> simp [h]

/-- The monotone angle `ψ = σ θ`. -/
noncomputable def ψ (t : ℝ) : ℝ := M.σ * M.θ t

lemma hasDerivAt_ψ (t : ℝ) : HasDerivAt M.ψ (M.σ * angSpeed (utan z) t) t :=
  (M.hθd t).const_mul M.σ

lemma continuous_ψ : Continuous M.ψ :=
  continuous_iff_continuousAt.2 fun t => (M.hasDerivAt_ψ t).continuousAt

lemma monotone_ψ : Monotone M.ψ :=
  monotone_of_hasDerivAt_nonneg M.hasDerivAt_ψ M.mono

lemma ψ_turn (t : ℝ) : M.ψ (t + L) = M.ψ t + 2 * π := by
  simp only [ψ, M.turn]
  have := M.σsq
  linear_combination (2 * π) * this

lemma θ_eq (t : ℝ) : M.θ t = M.σ * M.ψ t := by
  simp only [ψ, ← mul_assoc, M.σsq, one_mul]

/-- `Im (conj T(a) · T(b)) = σ sin (ψ b - ψ a)`. -/
lemma im_conj_mul (a b : ℝ) :
    ((starRingEnd ℂ) (utan z a) * utan z b).im = M.σ * Real.sin (M.ψ b - M.ψ a) := by
  rw [M.hθ, M.hθ, ← Complex.exp_conj, ← Complex.exp_add]
  have : (starRingEnd ℂ) (↑(M.θ a) * I) + ↑(M.θ b) * I = ((M.θ b - M.θ a : ℝ) : ℂ) * I := by
    simp [Complex.conj_ofReal]; push_cast; ring
  rw [this, Complex.exp_ofReal_mul_I_im, M.θ_eq, M.θ_eq, ← mul_sub]
  rcases M.hσ with h | h
  · simp [h]
  · simp [h]; rw [← Real.sin_neg, neg_sub]

lemma utan_ψ_eq {a b : ℝ} (hab : M.ψ a = M.ψ b) : utan z a = utan z b := by
  rw [M.hθ, M.hθ, M.θ_eq, M.θ_eq, hab]


/-- Signed distance-like function to the tangent line at `t` (nonnegative on the inner side). -/
noncomputable def Hf (t : ℝ) (w : ℂ) : ℝ := M.σ * ((starRingEnd ℂ) (utan z t) * (w - z t)).im

lemma hasDerivAt_im {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun u => (f u).im) f'.im s := by
  exact Complex.imCLM.hasFDerivAt.comp_hasDerivAt s hf

lemma hasDerivAt_re {f : ℝ → ℂ} {f' : ℂ} {s : ℝ} (hf : HasDerivAt f f' s) :
    HasDerivAt (fun u => (f u).re) f'.re s := by
  exact Complex.reCLM.hasFDerivAt.comp_hasDerivAt s hf

lemma hasDerivAt_Hf_curve (h : Closed z L) (t s : ℝ) :
    HasDerivAt (fun u => M.Hf t (z u)) (‖deriv z s‖ * Real.sin (M.ψ s - M.ψ t)) s := by
  have hz : HasDerivAt z (deriv z s) s := ((h.smooth.differentiable (by simp)) s).hasDerivAt
  have h1 : HasDerivAt (fun u => (starRingEnd ℂ) (utan z t) * (z u - z t))
      ((starRingEnd ℂ) (utan z t) * deriv z s) s := (hz.sub_const (z t)).const_mul _
  have h2 := (hasDerivAt_im h1).const_mul M.σ
  convert h2 using 1
  show _ = M.σ * ((starRingEnd ℂ) (utan z t) * deriv z s).im
  have e := h.deriv_eq s
  set n := ‖deriv z s‖
  rw [e, mul_left_comm, Complex.im_ofReal_mul, M.im_conj_mul]
  have := M.σsq
  linear_combination (n * Real.sin (M.ψ s - M.ψ t)) * this.symm
  rfl

lemma Hf_self (t : ℝ) : M.Hf t (z t) = 0 := by simp [Hf]

lemma Hf_periodic (h : Closed z L) (t : ℝ) (w : ℂ) : M.Hf (t + L) w = M.Hf t w := by
  simp [Hf, h.utan_periodic t, h.periodic t]

lemma continuous_utan (h : Closed z L) : Continuous (utan z) := h.utan_smooth.continuous

/-- Every point of the curve is on the inner side of every tangent line. -/
lemma one_sided (h : Closed z L) (t s : ℝ) : 0 ≤ M.Hf t (z s) := by
  obtain ⟨s', hs', hzs⟩ := exists_Icc_eq' h.pos h.periodic t s
  rw [← hzs]
  set g := fun u => M.Hf t (z u) with hg
  have hgd := M.hasDerivAt_Hf_curve h t
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun u => (hgd u).continuousAt
  obtain ⟨s₀, hs₀, hψs₀⟩ : ∃ s₀ ∈ Set.Icc t (t + L), M.ψ s₀ = M.ψ t + π := by
    apply intermediate_value_Icc (by linarith [h.pos]) M.continuous_ψ.continuousOn
    rw [M.ψ_turn]; constructor <;> linarith [Real.pi_pos]
  rcases le_total s' s₀ with hle | hle
  · have hmono : MonotoneOn g (Set.Icc t s₀) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc _ _) hgc.continuousOn
        (fun u _ => (hgd u).differentiableAt.differentiableWithinAt)
      intro u hu
      rw [interior_Icc] at hu
      rw [(hgd u).deriv]
      apply mul_nonneg (norm_nonneg _)
      apply Real.sin_nonneg_of_nonneg_of_le_pi
      · linarith [M.monotone_ψ hu.1.le]
      · linarith [M.monotone_ψ hu.2.le]
    have := hmono ⟨le_rfl, hs₀.1⟩ ⟨hs'.1, hle⟩ hs'.1
    simp only [hg, Hf_self] at this
    exact this
  · have hanti : AntitoneOn g (Set.Icc s₀ (t + L)) := by
      apply antitoneOn_of_deriv_nonpos (convex_Icc _ _) hgc.continuousOn
        (fun u _ => (hgd u).differentiableAt.differentiableWithinAt)
      intro u hu
      rw [interior_Icc] at hu
      rw [(hgd u).deriv]
      apply mul_nonpos_of_nonneg_of_nonpos (norm_nonneg _)
      have h1 := M.monotone_ψ hu.1.le
      have h2 := M.monotone_ψ hu.2.le
      rw [M.ψ_turn] at h2
      have : Real.sin (M.ψ u - M.ψ t) = - Real.sin (M.ψ u - M.ψ t - π) := by
        rw [Real.sin_sub_pi]; ring
      rw [this, neg_nonpos]
      apply Real.sin_nonneg_of_nonneg_of_le_pi <;> linarith
    have := hanti ⟨hle, hs'.2⟩ ⟨hs₀.2, le_rfl⟩ hs'.2
    simp only [hg] at this
    rwa [h.periodic t, Hf_self] at this

/-- If the monotone angle does not move between `a < b`, the curve moves along a segment and
`z a ≠ z b`. -/
lemma ne_of_ψ_eq (h : Closed z L) {a b : ℝ} (hab : a < b) (hψ : M.ψ a = M.ψ b) : z a ≠ z b := by
  have hconst : ∀ u ∈ Set.uIcc a b, utan z u = utan z a := by
    intro u hu
    rw [Set.uIcc_of_le hab.le] at hu
    apply M.utan_ψ_eq
    exact le_antisymm (by rw [hψ]; exact M.monotone_ψ hu.2) (M.monotone_ψ hu.1)
  have hint : z b - z a = (∫ u in a..b, (‖deriv z u‖ : ℂ)) * utan z a := by
    rw [← intervalIntegral.integral_deriv_eq_sub (fun u _ => (h.smooth.differentiable (by simp)) u)
      ((h.deriv_smooth.continuous).intervalIntegrable a b)]
    rw [← intervalIntegral.integral_mul_const]
    refine intervalIntegral.integral_congr (fun u hu => ?_)
    have e := h.deriv_eq u
    set n := ‖deriv z u‖
    rw [e, hconst u hu]
  have hpos : 0 < ∫ u in a..b, ‖deriv z u‖ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on
      ((continuous_norm.comp h.deriv_smooth.continuous).intervalIntegrable a b)
      (fun u _ => h.norm_pos u) hab
  intro heq
  rw [heq, sub_self] at hint
  have := congrArg norm hint
  rw [norm_mul, h.norm_utan, mul_one, intervalIntegral.integral_ofReal, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hpos] at this
  simp at this; linarith


/-- The curve is not contained in any of its tangent lines. -/
lemma not_flat (h : Closed z L) (t : ℝ) : ¬ ∀ s, M.Hf t (z s) = 0 := by
  intro hall
  have hg : (fun u => M.Hf t (z u)) = fun _ => (0 : ℝ) := funext hall
  have hsin : ∀ s, Real.sin (M.ψ s - M.ψ t) = 0 := by
    intro s
    have h1 := M.hasDerivAt_Hf_curve h t s
    rw [hg] at h1
    have h2 := h1.unique (hasDerivAt_const s (0 : ℝ))
    rcases mul_eq_zero.1 h2 with h3 | h3
    · exact absurd h3 (h.norm_pos s).ne'
    · exact h3
  obtain ⟨s₀, -, hψs₀⟩ : ∃ s₀ ∈ Set.Icc t (t + L), M.ψ s₀ = M.ψ t + π / 2 := by
    apply intermediate_value_Icc (by linarith [h.pos]) M.continuous_ψ.continuousOn
    rw [M.ψ_turn]; constructor <;> linarith [Real.pi_pos]
  have := hsin s₀
  rw [hψs₀, add_sub_cancel_left, Real.sin_pi_div_two] at this
  exact one_ne_zero this

include M in
/-- The curve is simple. -/
lemma injOn (h : Closed z L) : Set.InjOn z (Set.Ico 0 L) := by
  -- it suffices to treat `a < b`
  suffices H : ∀ a b, a ∈ Set.Ico 0 L → b ∈ Set.Ico 0 L → a < b → z a ≠ z b by
    intro a ha b hb heq
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact H a b ha hb hlt heq
    · exact H b a hb ha hlt heq.symm
  intro a b ha hb hab heq
  have hg := M.hasDerivAt_Hf_curve h a
  have hmin : IsLocalMin (fun u => M.Hf a (z u)) b := by
    refine Filter.Eventually.of_forall (fun u => ?_)
    simp only
    rw [← heq, Hf_self]
    exact M.one_sided h a u
  have hsin : Real.sin (M.ψ b - M.ψ a) = 0 := by
    have := hmin.hasDerivAt_eq_zero (hg b)
    rcases mul_eq_zero.1 this with h3 | h3
    · exact absurd h3 (h.norm_pos b).ne'
    · exact h3
  have hx0 : 0 ≤ M.ψ b - M.ψ a := by linarith [M.monotone_ψ hab.le]
  have hx2 : M.ψ b - M.ψ a ≤ 2 * π := by
    have := M.monotone_ψ (show b ≤ a + L by linarith [ha.1, hb.2])
    rw [M.ψ_turn] at this; linarith
  obtain ⟨n, hn⟩ := Real.sin_eq_zero_iff.1 hsin
  have hn0 : (0 : ℝ) ≤ n := by
    by_contra hc; push_neg at hc
    have : (n : ℝ) * π < 0 := mul_neg_of_neg_of_pos hc Real.pi_pos
    linarith
  have hn2 : (n : ℝ) ≤ 2 := by
    by_contra hc; push_neg at hc
    have : 2 * π < (n : ℝ) * π := by nlinarith [Real.pi_pos]
    linarith
  have hn' : n = 0 ∨ n = 1 ∨ n = 2 := by
    have h0 : (0 : ℤ) ≤ n := by exact_mod_cast hn0
    have h2 : n ≤ (2 : ℤ) := by exact_mod_cast hn2
    omega
  rcases hn' with rfl | rfl | rfl
  · -- no turning between a and b
    simp at hn
    exact M.ne_of_ψ_eq h hab (by linarith) heq
  · -- half turn: T b = -T a, so the curve lies on a line
    simp at hn
    have hTb : utan z b = - utan z a := by
      rw [M.hθ, M.hθ, M.θ_eq, M.θ_eq, show M.ψ b = M.ψ a + π by linarith]
      have : ((M.σ * (M.ψ a + π) : ℝ) : ℂ) * I = ((M.σ * M.ψ a : ℝ) : ℂ) * I + (M.σ * π : ℝ) * I := by
        push_cast; ring
      rw [this, Complex.exp_add]
      have hσπ : Complex.exp (((M.σ * π : ℝ) : ℂ) * I) = -1 := by
        rcases M.hσ with hσ | hσ <;> simp [hσ, Complex.exp_neg, Complex.exp_pi_mul_I]
      rw [hσπ]; ring
    apply M.not_flat h a
    intro s
    have h1 := M.one_sided h a s
    have h2 := M.one_sided h b s
    have : M.Hf b (z s) = - M.Hf a (z s) := by
      simp only [Hf, hTb, ← heq, map_neg]; simp; ring
    linarith
  · -- full turn: the angle is constant on [b, a + L]
    simp at hn
    have hb' : b < a + L := by linarith [ha.1, hb.2]
    apply M.ne_of_ψ_eq h hb' (by rw [M.ψ_turn]; linarith)
    rw [h.periodic a, heq]


/-- The convex region: the inner side of every tangent line. -/
def region : Set ℂ := {w | ∀ t, 0 ≤ M.Hf t w}

lemma Hf_sub (t : ℝ) (w w' : ℂ) :
    M.Hf t w' - M.Hf t w = M.σ * ((starRingEnd ℂ) (utan z t) * (w' - w)).im := by
  simp only [Hf]; rw [← mul_sub, ← Complex.sub_im, ← mul_sub]; ring_nf

lemma abs_Hf_sub (h : Closed z L) (t : ℝ) (w w' : ℂ) : |M.Hf t w' - M.Hf t w| ≤ ‖w' - w‖ := by
  rw [M.Hf_sub, abs_mul]
  have hσ : |M.σ| = 1 := by rcases M.hσ with hσ | hσ <;> simp [hσ]
  rw [hσ, one_mul]
  refine (Complex.abs_im_le_norm _).trans ?_
  rw [norm_mul, Complex.norm_conj, h.norm_utan, one_mul]

lemma Hf_combo (t : ℝ) (x y : ℂ) {a b : ℝ} (hab : a + b = 1) :
    M.Hf t (a • x + b • y) = a * M.Hf t x + b * M.Hf t y := by
  obtain rfl : b = 1 - a := by linarith
  simp only [Hf, Complex.real_smul, Complex.mul_im, Complex.sub_re, Complex.sub_im,
    Complex.add_re, Complex.add_im, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im]
  ring

lemma convex_region : Convex ℝ M.region := by
  intro x hx y hy a b ha hb hab t
  rw [M.Hf_combo t x y hab]
  exact add_nonneg (mul_nonneg ha (hx t)) (mul_nonneg hb (hy t))

lemma continuous_Hf_w (h : Closed z L) (w : ℂ) : Continuous (fun t => M.Hf t w) := by
  unfold Hf
  exact continuous_const.mul (Complex.continuous_im.comp
    ((Complex.continuous_conj.comp (continuous_utan h)).mul
      (continuous_const.sub h.smooth.continuous)))

lemma continuous_Hf_t (t : ℝ) : Continuous (fun w => M.Hf t w) := by
  unfold Hf
  exact continuous_const.mul (Complex.continuous_im.comp
    (continuous_const.mul (continuous_id.sub continuous_const)))

lemma isClosed_region : IsClosed M.region := by
  have : M.region = ⋂ t, {w | 0 ≤ M.Hf t w} := by ext; simp [region]
  rw [this]
  exact isClosed_iInter fun t => isClosed_le continuous_const (M.continuous_Hf_t t)

/-- A point strictly inside every tangent half-plane is an interior point. -/
lemma mem_interior_of_pos (h : Closed z L) {w : ℂ} (hw : ∀ t, 0 < M.Hf t w) :
    w ∈ interior M.region := by
  obtain ⟨t₀, ht₀, hmin⟩ := isCompact_Icc.exists_isMinOn (Set.nonempty_Icc.2 h.pos.le)
    (M.continuous_Hf_w h w).continuousOn
  set m := M.Hf t₀ w
  have hm : ∀ t, m ≤ M.Hf t w := by
    intro t
    obtain ⟨t', ht', heq⟩ := exists_Icc_eq' h.pos (f := fun t => M.Hf t w)
      (fun t => M.Hf_periodic h t w) 0 t
    rw [← heq]; exact hmin (by simpa using ht')
  rw [mem_interior]
  refine ⟨Metric.ball w m, fun w' hw' t => ?_, Metric.isOpen_ball, Metric.mem_ball_self (hw t₀)⟩
  have h1 := M.abs_Hf_sub h t w w'
  rw [Metric.mem_ball, dist_eq_norm] at hw'
  have h2 := hm t
  have := neg_abs_le (M.Hf t w' - M.Hf t w)
  linarith

/-- The curve lies on the frontier of the region. -/
lemma range_subset_frontier (h : Closed z L) : Set.range z ⊆ frontier M.region := by
  rintro _ ⟨t, rfl⟩
  have hmem : z t ∈ M.region := fun s => M.one_sided h s t
  refine ⟨subset_closure hmem, fun hint => ?_⟩
  rw [mem_interior] at hint
  obtain ⟨U, hUsub, hUo, hzU⟩ := hint
  obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.1 hUo _ hzU
  set w := z t - ((M.σ * (ε / 2) : ℝ) : ℂ) * I * utan z t
  have hw : w ∈ Metric.ball (z t) ε := by
    rw [Metric.mem_ball, dist_eq_norm]
    have : w - z t = -(((M.σ * (ε / 2) : ℝ) : ℂ) * I * utan z t) := by simp [w]
    rw [this, norm_neg, norm_mul, norm_mul, h.norm_utan, Complex.norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_mul]
    have hσ : |M.σ| = 1 := by rcases M.hσ with hσ | hσ <;> simp [hσ]
    rw [hσ, abs_of_pos (by linarith : (0 : ℝ) < ε / 2)]; linarith
  have := hUsub (hball hw) t
  have hval : M.Hf t w = -(ε / 2) := by
    simp only [Hf, w]
    have hT : (starRingEnd ℂ) (utan z t) * utan z t = 1 := by
      rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm_utan]; simp
    have : (starRingEnd ℂ) (utan z t) * (z t - ((M.σ * (ε / 2) : ℝ) : ℂ) * I * utan z t - z t)
        = -(((M.σ * (ε / 2) : ℝ) : ℂ) * I) * ((starRingEnd ℂ) (utan z t) * utan z t) := by ring
    rw [this, hT, mul_one]
    simp only [Complex.neg_im, Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im,
      Complex.I_re, Complex.I_im]
    have := M.σsq
    linear_combination (-(ε / 2)) * this
  linarith



lemma continuous_Rf (h : Closed z L) (w : ℂ) : Continuous (fun u => Rf z u w) := by
  unfold Rf
  exact Complex.continuous_re.comp
    ((Complex.continuous_conj.comp (continuous_utan h)).mul
      (continuous_const.sub h.smooth.continuous))

lemma hasDerivAt_Hf_point (h : Closed z L) (w : ℂ) (s : ℝ) :
    HasDerivAt (fun u => M.Hf u w) (-((M.σ * angSpeed (utan z) s) * Rf z s w)) s := by
  have hT1 : ContDiff ℝ 1 (utan z) := h.utan_smooth.of_le (by simp)
  have hT : HasDerivAt (utan z) (deriv (utan z) s) s :=
    ((hT1.differentiable one_ne_zero) s).hasDerivAt
  have hc : HasDerivAt (fun u => (starRingEnd ℂ) (utan z u)) ((starRingEnd ℂ) (deriv (utan z) s)) s :=
    (Complex.conjCLE.toContinuousLinearMap.hasFDerivAt).comp_hasDerivAt s hT
  have hz : HasDerivAt z (deriv z s) s := ((h.smooth.differentiable (by simp)) s).hasDerivAt
  have hp : HasDerivAt (fun u => (starRingEnd ℂ) (utan z u) * (w - z u))
      ((starRingEnd ℂ) (deriv (utan z) s) * (w - z s) + (starRingEnd ℂ) (utan z s) * (-deriv z s)) s :=
    hc.mul (hz.const_sub w)
  have h2 : HasDerivAt (fun u => M.Hf u w) _ s := (hasDerivAt_im hp).const_mul M.σ
  refine h2.congr_deriv ?_
  rw [deriv_unit hT1 h.norm_utan s]
  have e := h.deriv_eq s
  set n := ‖deriv z s‖
  rw [e]
  have hTT : (starRingEnd ℂ) (utan z s) * utan z s = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, h.norm_utan]; simp
  have : (starRingEnd ℂ) (↑(angSpeed (utan z) s) * I * utan z s) * (w - z s) +
      (starRingEnd ℂ) (utan z s) * -(↑n * utan z s)
      = -(↑(angSpeed (utan z) s) * I) * ((starRingEnd ℂ) (utan z s) * (w - z s))
        - ↑n * ((starRingEnd ℂ) (utan z s) * utan z s) := by
    simp only [map_mul, Complex.conj_ofReal, Complex.conj_I]; ring
  rw [this, hTT]
  simp only [Rf, Complex.sub_im, Complex.neg_im, Complex.neg_re, Complex.mul_im, Complex.ofReal_re,
    Complex.ofReal_im, Complex.I_re, Complex.I_im, Complex.mul_re, Complex.one_im]
  ring

lemma eq_of_Hf_Rf (h : Closed z L) {s : ℝ} {w : ℂ} (hH : M.Hf s w = 0) (hR : Rf z s w = 0) :
    w = z s := by
  have him : ((starRingEnd ℂ) (utan z s) * (w - z s)).im = 0 := by
    have hσ : M.σ ≠ 0 := by rcases M.hσ with hσ | hσ <;> simp [hσ]
    simpa [Hf, hσ] using hH
  have hX : (starRingEnd ℂ) (utan z s) * (w - z s) = 0 := Complex.ext hR him
  have hne : (starRingEnd ℂ) (utan z s) ≠ 0 := by
    rw [map_ne_zero, ← norm_ne_zero_iff, h.norm_utan]; norm_num
  have := (mul_eq_zero.1 hX).resolve_left hne
  exact sub_eq_zero.1 this

lemma exists_pos_speed (h : Closed z L) (a b : ℝ) (hab : a + L = b) :
    ∃ s ∈ Set.Ioo a b, 0 < M.σ * angSpeed (utan z) s := by
  have hL := h.pos
  obtain ⟨c, hc, hd⟩ := exists_hasDerivAt_eq_slope M.ψ (fun u => M.σ * angSpeed (utan z) u)
    (show a < b by linarith) M.continuous_ψ.continuousOn (fun u _ => M.hasDerivAt_ψ u)
  refine ⟨c, hc, ?_⟩
  rw [hd, ← hab, M.ψ_turn]
  apply div_pos (by linarith [Real.pi_pos]) (by linarith)

/-- Every frontier point of the region is on the curve. -/
lemma frontier_subset_range (h : Closed z L) : frontier M.region ⊆ Set.range z := by
  intro w hw
  have hwC : w ∈ M.region := by
    have := hw.1; rwa [M.isClosed_region.closure_eq] at this
  obtain ⟨t, ht⟩ : ∃ t, M.Hf t w = 0 := by
    by_contra hc
    push_neg at hc
    exact hw.2 (M.mem_interior_of_pos h fun t => lt_of_le_of_ne (hwC t) (hc t).symm)
  have hp : ∀ s, 0 ≤ M.σ * angSpeed (utan z) s := M.mono
  rcases lt_trichotomy (Rf z t w) 0 with hneg | hzero | hpos
  · -- go backwards in time, via `u ↦ -u`
    have hH : ∀ u, HasDerivAt (fun u => M.Hf (-u) w)
        (-((M.σ * angSpeed (utan z) (-u)) * (-Rf z (-u) w))) u := by
      intro u
      have h' : HasDerivAt (fun u => M.Hf (-u) w) _ u :=
        (M.hasDerivAt_Hf_point h w (-u)).comp u (hasDerivAt_neg u)
      exact h'.congr_deriv (by ring)
    obtain ⟨s₀, hs₀, hps₀⟩ := M.exists_pos_speed h (t - L) t (by ring)
    obtain ⟨s, -, hHs, hRs⟩ := first_contact (H := fun u => M.Hf (-u) w)
      (R := fun u => -Rf z (-u) w) (p := fun u => M.σ * angSpeed (utan z) (-u))
      (a := -t) (b := -t + L) (by linarith [h.pos]) hH
      ((continuous_Rf h w).comp continuous_neg).neg (fun u => hp (-u))
      ⟨-s₀, ⟨by linarith [hs₀.2], by linarith [hs₀.1]⟩, by simpa using hps₀⟩
      (by simpa using ht) (fun u _ => hwC (-u)) (by simpa using hneg)
    exact ⟨-s, (M.eq_of_Hf_Rf h hHs (by simpa using hRs)).symm⟩
  · exact ⟨t, (M.eq_of_Hf_Rf h ht hzero).symm⟩
  · obtain ⟨s, -, hHs, hRs⟩ := first_contact (H := fun u => M.Hf u w)
      (R := fun u => Rf z u w) (p := fun u => M.σ * angSpeed (utan z) u)
      (a := t) (b := t + L) (by linarith [h.pos]) (M.hasDerivAt_Hf_point h w)
      (continuous_Rf h w) hp (M.exists_pos_speed h t (t + L) rfl) ht (fun u _ => hwC u) hpos
    exact ⟨s, (M.eq_of_Hf_Rf h hHs hRs).symm⟩


/-- The region has an interior point: the arc-length centroid of the curve. -/
lemma interior_nonempty (h : Closed z L) : (interior M.region).Nonempty := by
  have hsc : Continuous (fun s => ‖deriv z s‖) := continuous_norm.comp h.deriv_smooth.continuous
  set ℓ := ∫ s in (0 : ℝ)..L, ‖deriv z s‖ with hℓ
  have hℓpos : 0 < ℓ :=
    intervalIntegral.intervalIntegral_pos_of_pos_on (hsc.intervalIntegrable 0 L)
      (fun u _ => h.norm_pos u) h.pos
  have hzc : Continuous z := h.smooth.continuous
  set c : ℂ := ℓ⁻¹ • ∫ s in (0 : ℝ)..L, ‖deriv z s‖ • z s with hc
  refine ⟨c, M.mem_interior_of_pos h fun t => ?_⟩
  let Λ : ℂ →L[ℝ] ℝ :=
    M.σ • (Complex.imCLM.comp ((ContinuousLinearMap.mul ℝ ℂ) ((starRingEnd ℂ) (utan z t))))
  have hΛ : ∀ v, Λ v = M.σ * ((starRingEnd ℂ) (utan z t) * v).im := fun v => by simp [Λ]
  have hHf : ∀ w, M.Hf t w = Λ (w - z t) := fun w => by rw [hΛ]; rfl
  have hint1 : IntervalIntegrable (fun s => ‖deriv z s‖ • (z s - z t)) MeasureTheory.volume 0 L :=
    (hsc.smul (hzc.sub continuous_const)).intervalIntegrable 0 L
  have hsplit : ∫ s in (0 : ℝ)..L, ‖deriv z s‖ • (z s - z t) = ℓ • (c - z t) := by
    simp only [smul_sub]
    have i1 : IntervalIntegrable (fun s => ‖deriv z s‖ • z s) MeasureTheory.volume 0 L :=
      (hsc.smul hzc).intervalIntegrable 0 L
    have i2 : IntervalIntegrable (fun s => ‖deriv z s‖ • z t) MeasureTheory.volume 0 L :=
      (hsc.smul continuous_const).intervalIntegrable 0 L
    rw [intervalIntegral.integral_sub i1 i2, intervalIntegral.integral_smul_const,
      hc, smul_inv_smul₀ hℓpos.ne']
  have hkey : ∫ s in (0 : ℝ)..L, ‖deriv z s‖ * M.Hf t (z s) = ℓ * M.Hf t c := by
    have := ContinuousLinearMap.intervalIntegral_comp_comm Λ hint1
    simp only [map_smul, smul_eq_mul] at this
    simp only [hHf]
    rw [this, hsplit, map_smul, smul_eq_mul]
  have hnn : ∀ s, 0 ≤ ‖deriv z s‖ * M.Hf t (z s) := fun s =>
    mul_nonneg (norm_nonneg _) (M.one_sided h t s)
  have hcont : Continuous (fun s => ‖deriv z s‖ * M.Hf t (z s)) :=
    hsc.mul ((M.continuous_Hf_t t).comp hzc)
  have hpos : 0 < ∫ s in (0 : ℝ)..L, ‖deriv z s‖ * M.Hf t (z s) := by
    rcases (intervalIntegral.integral_nonneg h.pos.le (fun s _ => hnn s)).eq_or_lt with h0 | h0
    · exfalso
      have hz := eq_zero_of_integral_eq_zero h.pos hcont (fun s _ => hnn s) h0.symm
      apply M.not_flat h t
      intro s
      obtain ⟨s', hs', heq⟩ := exists_Icc_eq' h.pos h.periodic 0 s
      rw [← heq]
      have := hz s' (by simpa using hs')
      rcases mul_eq_zero.1 this with h1 | h1
      · exact absurd h1 (h.norm_pos s').ne'
      · exact h1
    · exact h0
  rw [hkey] at hpos
  exact pos_of_mul_pos_right hpos hℓpos.le

end MonoTurn

/-- **Equality case, ⇒ direction (plane):** total curvature `2π` forces a convex curve. -/
theorem total_convex {z : ℝ → ℂ} {L : ℝ} (h : Closed z L) (ht : totalC z L = 2 * π) :
    IsConvexC z L := by
  obtain ⟨θ, σ, hσ, hθd, hθ, hturn, hmono⟩ := turn_one h ht
  let M : MonoTurn z L := ⟨θ, σ, hσ, hθd, hθ, hturn, hmono⟩
  exact ⟨M.injOn h, M.region, M.convex_region, M.interior_nonempty h,
    subset_antisymm (M.frontier_subset_range h) (M.range_subset_frontier h)⟩

end TuriMath.FenchelTheorem.Plane
