import Theorems.FenchelTheorem.Ineq

/-!
# Fenchel's theorem: equality forces a plane curve (Euler)

If the total absolute curvature of a smooth closed regular space curve is exactly `2π`, the
curve lies in a plane. The unit tangent `T` is a closed curve of length `2π` on the sphere with
`∫ ‖γ'‖ T = 0`. Splitting `T` into two halves of length `π`, either the end points are not
antipodal and `T` lies in a closed hemisphere (so `⟨γ, e⟩` is monotone and periodic, hence
constant), or they are antipodal, which pins `⟨T t, T a⟩ = cos (m t - m a)` along the curve;
doing this from two base points a quarter apart pins `T` to a great circle.
-/

open scoped ContDiff
open Real InnerProductGeometry

namespace TuriMath.FenchelTheorem.Planarity

abbrev E3 := A.E3

lemma exists_Icc_eq {X : Type*} {f : ℝ → X} {L : ℝ} (hL : 0 < L) (hper : Function.Periodic f L)
    (a t : ℝ) : ∃ t' ∈ Set.Icc a (a + L), f t' = f t :=
  ⟨toIcoMod hL a t, Set.Ico_subset_Icc_self (toIcoMod_mem_Ico hL a t), by
    rw [← self_sub_toIcoDiv_zsmul]; exact hper.sub_zsmul_eq _⟩

/-- weak version of `Ineq.inner_add_pos` -/
lemma inner_add_nonneg {x y z : E3} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) (hz : ‖z‖ = 1)
    (h : angle x z + angle z y ≤ π) : 0 ≤ inner ℝ z (x + y) := by
  rw [inner_add_right, Ineq.inner_eq_cos hz hx, Ineq.inner_eq_cos hz hy, angle_comm z x]
  have h2 : Real.cos (π - angle z y) ≤ Real.cos (angle x z) :=
    Real.cos_le_cos_of_nonneg_of_le_pi (angle_nonneg _ _) (by linarith [angle_nonneg z y])
      (by linarith)
  rw [Real.cos_pi_sub] at h2
  linarith

/-- A closed unit curve of length exactly `2π` with `∫ s T = 0` lies in a closed hemisphere. -/
theorem exists_hemisphere {T : ℝ → E3} {L : ℝ} (hL : 0 < L) (hT : ContDiff ℝ 1 T)
    (hn : ∀ t, ‖T t‖ = 1) (hper : Function.Periodic T L)
    (hℓ : ∫ t in (0 : ℝ)..L, ‖deriv T t‖ = 2 * π) :
    ∃ e : E3, e ≠ 0 ∧ ∀ t, 0 ≤ inner ℝ (T t) e := by
  have hdc : Continuous (fun t => ‖deriv T t‖) :=
    continuous_norm.comp (hT.continuous_deriv le_rfl)
  have hii : ∀ a b : ℝ, IntervalIntegrable (fun t => ‖deriv T t‖) MeasureTheory.volume a b :=
    fun a b => hdc.intervalIntegrable a b
  have hdper : Function.Periodic (fun t => ‖deriv T t‖) L := by
    intro t
    have h := deriv_comp_add_const (f := T) (a := L) (x := t)
    rw [show (fun x => T (x + L)) = T from funext hper] at h
    simp only [← h]
  set m : ℝ → ℝ := fun t => ∫ u in (0 : ℝ)..t, ‖deriv T u‖ with hm
  have hmc : Continuous m := intervalIntegral.continuous_primitive (fun _ _ => hii _ _) 0
  have hseg : ∀ a b, ∫ u in a..b, ‖deriv T u‖ = m b - m a := by
    intro a b
    simp only [hm]
    rw [← intervalIntegral.integral_interval_sub_left (hii 0 b) (hii 0 a)]
  have hm0 : m 0 = 0 := by simp [hm]
  have hmL : m L = 2 * π := hℓ
  have hmper : ∀ a, m (a + L) = m a + 2 * π := by
    intro a
    have h1 := hseg a (a + L)
    have h2 := hdper.intervalIntegral_add_eq a 0
    rw [zero_add, hℓ] at h2
    linarith
  have harc : ∀ a b, a ≤ b → angle (T a) (T b) ≤ m b - m a := by
    intro a b hab
    have := Ineq.angle_le_arclength hT hn hab
    rwa [hseg] at this
  -- the key dichotomy at a base point
  have hemi : ∀ a b, a ≤ b → b ≤ a + L → m b - m a = π →
      (∀ t ∈ Set.Icc a (a + L), 0 ≤ inner ℝ (T t) (T a + T b)) ∧
      (T b = -T a → ∀ t ∈ Set.Icc a (a + L), inner ℝ (T t) (T a) = Real.cos (m t - m a)) := by
    intro a b hab hba hmb
    have hTL : T (a + L) = T a := hper a
    have hmaL := hmper a
    constructor
    · intro t ht
      rcases le_total t b with h | h
      · have a1 := harc a t ht.1
        have a2 := harc t b h
        exact inner_add_nonneg (hn a) (hn b) (hn t) (by linarith)
      · have a1 := harc b t h
        have a2 := harc t (a + L) ht.2
        rw [hTL] at a2
        have := inner_add_nonneg (x := T b) (y := T a) (hn b) (hn a) (hn t) (by linarith)
        rwa [add_comm] at this
    · intro hanti t ht
      rw [Ineq.inner_eq_cos (hn t) (hn a)]
      rcases le_total t b with h | h
      · have a1 := harc a t ht.1
        have a2 := harc t b h
        rw [hanti, angle_neg_right, angle_comm] at a2
        have : angle (T t) (T a) = m t - m a := by
          rw [angle_comm]; linarith
        rw [this]
      · have a1 := harc b t h
        have a2 := harc t (a + L) ht.2
        rw [hTL] at a2
        rw [hanti, angle_neg_left] at a1
        have : angle (T t) (T a) = 2 * π - (m t - m a) := by
          linarith [angle_comm (T a) (T t)]
        rw [this, show 2 * π - (m t - m a) = -(m t - m a) + 2 * π by ring, Real.cos_add_two_pi,
          Real.cos_neg]
  -- halfway point from base 0
  obtain ⟨b, hb, hmb⟩ : ∃ b ∈ Set.Icc (0 : ℝ) L, m b = π :=
    intermediate_value_Icc hL.le hmc.continuousOn ⟨by rw [hm0]; positivity, by
      rw [hmL]; linarith [Real.pi_pos]⟩
  have hb0 := hemi 0 b hb.1 (by linarith [hb.2]) (by rw [hm0]; linarith)
  by_cases h1 : T b = -T 0
  swap
  · refine ⟨T 0 + T b, fun h => h1 ?_, fun t => ?_⟩
    · rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
    · obtain ⟨t', ht', he⟩ := exists_Icc_eq hL hper 0 t
      rw [← he]; exact hb0.1 t' (by simpa using ht')
  have rel0 : ∀ t ∈ Set.Icc (0 : ℝ) L, inner ℝ (T t) (T 0) = Real.cos (m t) := by
    intro t ht
    have := hb0.2 h1 t (by simpa using ht)
    rwa [hm0, sub_zero] at this
  -- quarter point
  obtain ⟨a', ha', hma'⟩ : ∃ a' ∈ Set.Icc (0 : ℝ) L, m a' = π / 2 :=
    intermediate_value_Icc hL.le hmc.continuousOn ⟨by rw [hm0]; positivity, by
      rw [hmL]; linarith [Real.pi_pos]⟩
  obtain ⟨b', hb', hmb'⟩ : ∃ b' ∈ Set.Icc a' (a' + L), m b' = m a' + π :=
    intermediate_value_Icc (by linarith) hmc.continuousOn ⟨by linarith [Real.pi_pos], by
      rw [hmper]; linarith [Real.pi_pos]⟩
  have hb1 := hemi a' b' hb'.1 hb'.2 (by linarith)
  by_cases h2 : T b' = -T a'
  swap
  · refine ⟨T a' + T b', fun h => h2 ?_, fun t => ?_⟩
    · rw [eq_neg_iff_add_eq_zero, add_comm]; exact h
    · obtain ⟨t', ht', he⟩ := exists_Icc_eq hL hper a' t
      rw [← he]; exact hb1.1 t' ht'
  have rel1 : ∀ t ∈ Set.Icc (0 : ℝ) L, inner ℝ (T t) (T a') = Real.sin (m t) := by
    intro t ht
    rcases le_total a' t with h | h
    · rw [hb1.2 h2 t ⟨h, by linarith [ht.2, ha'.1]⟩, hma', Real.cos_sub_pi_div_two]
    · have := hb1.2 h2 (t + L) ⟨by linarith [ht.1, ha'.2], by linarith [ht.2, ha'.1]⟩
      rw [hper t, hmper, hma'] at this
      rw [this, show m t + 2 * π - π / 2 = (m t - π / 2) + 2 * π by ring, Real.cos_add_two_pi,
        Real.cos_sub_pi_div_two]
  set p := T 0
  set x := T a'
  have hpx : inner ℝ x p = 0 := by
    rw [rel0 a' ha', hma', Real.cos_pi_div_two]
  -- a normal vector to `p` and `x`
  set K : Submodule ℝ E3 := Submodule.span ℝ (({p, x} : Finset E3) : Set E3)
  have hK : Kᗮ ≠ ⊥ := by
    intro h
    rw [Submodule.orthogonal_eq_bot_iff] at h
    have h3 : Module.finrank ℝ K = 3 := by rw [h, finrank_top]; simp
    have h4 : Module.finrank ℝ K ≤ 2 :=
      (finrank_span_finset_le_card _).trans Finset.card_le_two
    omega
  obtain ⟨e, he, he0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hK
  have hep : inner ℝ p e = 0 := by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal' K e).1 he p (Submodule.subset_span (by simp))
  have hex : inner ℝ x e = 0 := by
    rw [real_inner_comm]; exact (Submodule.mem_orthogonal' K e).1 he x (Submodule.subset_span (by simp))
  refine ⟨e, he0, fun t => ?_⟩
  obtain ⟨t', ht', hte⟩ := exists_Icc_eq hL hper 0 t
  rw [← hte]
  simp only [zero_add] at ht'
  set c := Real.cos (m t')
  set s := Real.sin (m t')
  have hTp := rel0 t' ht'
  have hTx := rel1 t' ht'
  have hnp : ‖p‖ = 1 := hn 0
  have hnx : ‖x‖ = 1 := hn a'
  have hzero : T t' = c • p + s • x := by
    have hpx' : inner ℝ p x = 0 := by rw [real_inner_comm]; exact hpx
    have key : ‖T t' - (c • p + s • x)‖ ^ 2 = 0 := by
      rw [@norm_sub_sq_real, @norm_add_sq_real, norm_smul, norm_smul, inner_add_right,
        inner_smul_right, inner_smul_right, inner_smul_left, inner_smul_right, hn t', hnp, hnx,
        hTp, hTx, hpx']
      simp only [Real.norm_eq_abs, conj_trivial, mul_pow, sq_abs]
      nlinarith [sin_sq_add_cos_sq (m t')]
    exact sub_eq_zero.1 (norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 key))
  rw [hzero, inner_add_left, inner_smul_left, inner_smul_left, hep, hex]; simp


/-- A monotone periodic function is constant. -/
lemma const_of_monotone_periodic {h : ℝ → ℝ} {L : ℝ} (hL : 0 < L) (hm : Monotone h)
    (hper : Function.Periodic h L) (t : ℝ) : h t = h 0 := by
  obtain ⟨n, hn⟩ := exists_nat_gt (|t| / L)
  have hn' : |t| < n * L := by rwa [div_lt_iff₀ hL] at hn
  have h1 : h t ≤ h (n * L) := hm (by linarith [le_abs_self t])
  have h2 : h (0 - n * L) ≤ h t := hm (by linarith [neg_abs_le t])
  rw [hper.nat_mul_eq] at h1
  rw [hper.sub_nat_mul_eq] at h2
  linarith

/-- **Equality in Fenchel's inequality forces a plane curve.** -/
theorem planar_of_eq {γ : ℝ → A.E3} {L : ℝ} (hL : 0 < L) (hγ : ContDiff ℝ ∞ γ)
    (hper : Function.Periodic γ L) (hreg : ∀ t, deriv γ t ≠ 0)
    (heq : A.totalCurvature γ L = 2 * π) :
    ∃ e : A.E3, e ≠ 0 ∧ ∀ t, inner ℝ (γ t - γ 0) e = 0 := by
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
  have hℓ : ∫ t in (0 : ℝ)..L, ‖deriv (A.unitTangent γ) t‖ = 2 * π := by
    rw [← heq]
    unfold A.totalCurvature A.curvature
    refine intervalIntegral.integral_congr (fun t _ => ?_)
    rw [div_mul_cancel₀ _ (hnpos t).ne']
  obtain ⟨e, he0, he⟩ := exists_hemisphere hL (hTc.of_le (by simp)) hn hTper hℓ
  refine ⟨e, he0, fun t => ?_⟩
  set h : ℝ → ℝ := fun t => inner ℝ (γ t) e with hh
  have hdiff : Differentiable ℝ γ := hγ.differentiable (by simp)
  have hder : ∀ t, HasDerivAt h (inner ℝ (deriv γ t) e) t := by
    intro t
    have := ((hdiff t).hasDerivAt).inner ℝ (hasDerivAt_const t e)
    simpa using this
  have hmono : Monotone h := by
    refine monotone_of_deriv_nonneg (fun t => (hder t).differentiableAt) (fun t => ?_)
    rw [(hder t).deriv]
    have hγT : deriv γ t = ‖deriv γ t‖ • A.unitTangent γ t := by
      simp [A.unitTangent, smul_smul, (hnpos t).ne']
    rw [hγT, inner_smul_left]
    exact mul_nonneg (by simp) (he t)
  have hhper : Function.Periodic h L := fun t => by simp [hh, hper t]
  have := const_of_monotone_periodic hL hmono hhper t
  simp only [hh] at this
  rw [inner_sub_left, this, sub_self]

end TuriMath.FenchelTheorem.Planarity
